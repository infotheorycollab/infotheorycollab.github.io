module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Small
import Mathlib.Data.Nat.Bitwise

/-! A proof checker for the five small nonexistence certificates.
Each fork fixes a candidate parity, visits a selected message, then
checks the remaining candidates. An empty node is legal only for an
empty domain. The chosen message need not be fresh, or even optimal. -/
@[expose] public section
namespace InfoTheory.PaperProofs.SymbolPairFCC.Refutation

variable {n m j t r i : ℕ} {u v w : Word}

def digits : ℕ → ℕ → Word
  | 0,_ => []
  | n+1,i => decide (2^n ≤ i) :: digits n (i%2^n)
def number : Word → ℕ
  | [] => 0
  | b :: w => bit b*2^w.length + number w

theorem digits_len (n i : ℕ) : (digits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [digits,ih]
theorem number_lt (w : Word) : number w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [number,List.length_cons,pow_succ]
    cases b <;> simp [bit] <;> omega
theorem number_digits (w : Word) : digits w.length (number w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h := number_lt w
    rw [number,List.length_cons,digits,Nat.add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h,ih]
    cases b <;> simp [bit,not_le.mpr h]
theorem number_zero (n : ℕ) : number (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show zeros (n+1)=false::zeros n by rfl,number,ih];simp [bit]

def message (m j i : ℕ) :=
  if j<m then digits j (i/2^(m-j)) ++ (false :: digits (m-j-1) (i%2^(m-j-1))) else digits m i
def Valid (m j : ℕ) (u : Word) := u.length = m ∧ (j<m → FixedZero j u)
theorem valid (m j i : ℕ) : Valid m j (message m j i) := by
  unfold message
  split
  next h =>
    exact ⟨by simp [digits_len];omega,fun _ => ⟨_,_,digits_len _ _,rfl⟩⟩
  next h => exact ⟨digits_len _ _,fun hh => (h hh).elim⟩

theorem cancel_diff (hu : u.length = w.length) (hv : v.length = w.length) :
    diff (diff u w) (diff v w) = diff u v := by
  induction w generalizing u v with
  | nil => simp_all [diff]
  | cons b w ih =>
    cases u <;> cases v <;> cases b <;> simp_all [diff]

/- A bit-sliced counter. Bit i of each plane refers to the candidate
numbered i. Test all the candidates of a message in parallel. -/
def allBits (r : ℕ) := 2^(2^r)-1
def broadcast (r : ℕ) (v : Bool) := if v then allBits r else 0

def plane : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,j => if n=j then allBits n <<< 2^n else
    plane n j ||| (plane n j <<< 2^n)

theorem plane_ok (j : ℕ) (hj : j<n) (i : ℕ) :
    (plane n j).testBit i = (decide (i<2^n) && i.testBit j) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [plane,pow_succ]
    have h : 0<2^n := by exact Nat.pow_pos (by decide)
    split
    next e =>
      subst j
      rw [Nat.testBit_shiftLeft,allBits,Nat.testBit_two_pow_sub_one]
      by_cases hl : i<2^n
      · simp [not_le.mpr hl,Nat.testBit_lt_two_pow hl]
      by_cases hu : i<2^n*2
      · have ht : i.testBit n = true := by
          rw [← Nat.add_sub_of_le (by omega : 2^n ≤ i),Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow (by omega)]
          rfl
        simp [ht,hu,show i-2^n<2^n by omega,show 2^n ≤ i by omega]
      simp [hu,show ¬ i-2^n<2^n by omega]
    next e =>
      have hj' : j<n := by omega
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih hj',ih hj']
      by_cases hl : i<2^n
      · simp [hl,not_le.mpr hl,show i<2^n*2 by omega]
      have ht : (i-2^n).testBit j = i.testBit j := by
        rw [← Nat.testBit_two_pow_add_gt hj',Nat.add_sub_of_le (by omega)]
      simp [hl,show 2^n ≤ i by omega,ht,show i-2^n < 2^n ↔ i<2^n*2 by omega]

theorem broadcast_ok (v : Bool) (hi : i < 2^r) : (broadcast r v).testBit i = v := by
  cases v <;> simp [broadcast,allBits,hi]

def inc (z : ℕ) : List ℕ → List ℕ
  | [] => [z]
  | x::xs => (x ^^^ z)::inc (x &&& z) xs

def score (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => bit (x.testBit i) + 2*score i xs

theorem inc_ok (z i : ℕ) (xs : List ℕ) :
    score i (inc z xs) = bit (z.testBit i) + score i xs := by
  induction xs generalizing z with
  | nil => simp [inc,score]
  | cons x xs ih =>
    rw [inc,score,ih,Nat.testBit_and,Nat.testBit_xor,score]
    cases x.testBit i <;> cases z.testBit i <;> simp [bit]; omega

def paint (r : ℕ) : Word → ℕ → ℕ → List ℕ → List ℕ
  | [],l,b,c => inc (l ||| b) c
  | v::w,l,b,c =>
    let x := plane r w.length ^^^ broadcast r v
    paint r w x b (inc (l ||| x) c)

theorem paint_ok (v : Word) (h : u.length=v.length) (h1 : i<2^r) (h2 : v.length≤r)
    (h3 : i%2^v.length=number u) (l b : ℕ) (c : List ℕ) :
    score i (paint r v l b c) = score i c + path (l.testBit i) (diff u v) (b.testBit i) := by
  induction v generalizing u l c with
  | nil =>
    have hu : u=[] := List.length_eq_zero_iff.mp h
    rw [hu,paint,inc_ok,show diff [] []=[] by rfl,path_nil,Nat.testBit_or,edge,Nat.add_comm]
  | cons y v ih =>
    cases u with
    | nil => simp at h
    | cons x u =>
      have hu := Nat.succ.inj h
      have hy : v.length<r := h2
      rw [List.length_cons,number,hu] at h3
      have hv : i.testBit v.length = x := by
        have hx := number_lt u
        rw [hu] at hx
        have hh := congrArg (fun a : ℕ => a.testBit v.length) h3
        rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and] at hh
        rw [hh]
        cases x <;> simp [bit,Nat.testBit_lt_two_pow hx,Nat.testBit_two_pow_add_eq]
      have ht : i%2^v.length = number u := by
        have hx := number_lt u
        rw [hu] at hx
        have hh := congrArg (fun a : ℕ => a%2^v.length) h3
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ _)),
          Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx] at hh
        exact hh
      rw [paint,ih hu (Nat.le_of_lt hy) ht,inc_ok,Nat.testBit_or,Nat.testBit_xor,
        plane_ok _ hy,decide_eq_true h1,Bool.true_and,hv,broadcast_ok _ h1,diff,path_cons,edge]
      cases x <;> cases y <;> simp <;> omega

def init (r d : ℕ) := (List.range 5).map fun j => broadcast r (d.testBit j)
theorem init_ok (hi : i<2^r) {d : ℕ} (hd : d ≤ 16) : score i (init r d) = d := by
  have hh : ∀ a : Fin 17, bit (a.val.testBit 0) + 2*(bit (a.val.testBit 1) +
      2*(bit (a.val.testBit 2) + 2*(bit (a.val.testBit 3) + 2*(bit (a.val.testBit 4) + 2*0)))) =
      a.val := by decide +kernel
  simp only [init,show List.range 5=[0,1,2,3,4] by rfl,List.map_cons,List.map_nil,score,
    fun x => broadcast_ok x hi]
  exact hh ⟨d,by omega⟩

def high : List ℕ → ℕ
  | _::_::_::_::x::_ => x
  | _ => 0

theorem high_ok (xs : List ℕ) (h : 16 ≤ score i xs) (hu : score i xs < 32) :
    (high xs).testBit i := by
  have hb (x : ℕ) : bit (x.testBit i) ≤ 1 := by cases x.testBit i <;> decide
  match xs with
  | [] => simp [score] at h
  | [a] => simp only [score] at h; have := hb a;omega
  | [a,b] => simp only [score] at h; have := hb a; have := hb b;omega
  | [a,b,c] => simp only [score] at h; have := hb a; have := hb b; have := hb c;omega
  | [a,b,c,d] =>
    simp only [score] at h
    have := hb a;have := hb b;have := hb c;have := hb d;omega
  | a::b::c::d::e::xs =>
    simp only [score] at h hu
    rw [high]
    have := hb a;have := hb b;have := hb c;have := hb d
    cases he : e.testBit i
    · rw [he,bit] at h hu;omega
    rfl

def mask (v : Word) (l b : Bool) (d : ℕ) :=
  let r := v.length
  if d ≤ 16 ∧ r ≤ 10 then
    high (paint r v (broadcast r l) (broadcast r b) (init r (16-d)))
  else allBits r

theorem mask_ok (v : Word) (h : u.length = v.length) (l r : Bool) (d : ℕ)
    (he : d ≤ path l (diff u v) r) :
    (mask v l r d).testBit (number u) = true := by
  have hi := number_lt u
  rw [h] at hi
  unfold mask
  dsimp only
  split
  next hx =>
    have ht := paint_ok v h hi le_rfl (Nat.mod_eq_of_lt hi) (broadcast v.length l)
      (broadcast v.length r) (init v.length (16-d))
    rw [broadcast_ok _ hi,broadcast_ok _ hi,init_ok hi (by omega)] at ht
    have hl := path_le l (diff u v) r
    rw [diff_len h,h] at hl
    apply high_ok <;> omega
  simp [allBits,hi]

def allow (t r : ℕ) (u v p : Word) :=
  if wt u == wt v then 2^(2^r)-1 else
  match diff u v with
  | [] => 0
  | b::z => mask p (lastBit b z) b (2*t+1-walk b z)

theorem allow_ok (hu : 0 < u.length) (hv : u.length = v.length)
    (p q : Word) (hp : p.length=r) (hq : q.length=r)
    (he : wt u ≠ wt v → 2*t+1 ≤ wt (diff u v ++ diff p q)) :
    (allow t r u v q).testBit (number p) = true := by
  unfold allow
  split
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,← hp]
    exact number_lt _
  next hn =>
    have h := he (by simpa using hn)
    have hh := diff_len hv
    split
    next hm => rw [hm] at hh; simp at hh;omega
    next b z hm =>
      rw [hm,List.cons_append,wt,path_append] at h
      apply mask_ok _ (hp.trans hq.symm)
      omega

def domain (t r : ℕ) (u : Word) : List (Word × Word) → ℕ
  | [] => 2^(2^r)-1
  | (v,q)::rest => allow t r u v q &&& domain t r u rest

def Consistent (m j : ℕ) (p : Word → Word) (A : List (Word × Word)) :=
  ∀ v q, (v,q) ∈ A → Valid m j v ∧ q = p v

theorem domain_ok (hm : 0<m) {p : Word → Word} {A : List (Word × Word)}
    (hg : GoodOn (Valid m j) t 1 r p) (ha : Consistent m j p A) (hu : Valid m j u) :
    (domain t r u A).testBit (number (p u)) = true := by
  induction A with
  | nil =>
    rw [domain,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,← hg.1 _ hu]
    exact number_lt _
  | cons z A ih =>
    obtain ⟨v,q⟩ := z
    obtain ⟨hv,rfl⟩ := ha v q (List.mem_cons_self)
    rw [domain,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨allow_ok (by rw [hu.1];omega) (hu.1.trans hv.1.symm) _ _ (hg.1 _ hu)
      (hg.1 _ hv) ?_,ih (fun x y h => ha x y (List.mem_cons_of_mem _ h))⟩
    intro hn
    have h := hg.2 u v hu hv (by simpa using hn)
    rw [dist_append (hu.1.trans hv.1.symm)] at h
    exact h

inductive Tree
  | leaf
  | fork (v i : ℕ) (child rest : Tree)

def verify (m j t r : ℕ) : Tree → List (Word × Word) → Word → ℕ → Bool
  | .leaf,_,_,a => a == 0
  | .fork v i child rest,A,u,a =>
    let w := message m j i
    let B := (u,digits r v)::A
    verify m j t r child B w (domain t r w B) &&
      verify m j t r rest A u (a ^^^ 2^v)

theorem sound (hm : 0<m) {p : Word → Word} (hg : GoodOn (Valid m j) t 1 r p)
    (c : Tree) {A : List (Word × Word)} {a : ℕ}
    (ha : Consistent m j p A) (hu : Valid m j u) (hv : a.testBit (number (p u)))
    (hc : verify m j t r c A u a) : False := by
  induction c generalizing A u a with
  | leaf =>
    simp only [verify,beq_iff_eq] at hc
    simp [hc] at hv
  | fork v i child rest ih ir =>
    rw [verify,Bool.and_eq_true] at hc
    by_cases he : v=number (p u)
    · have h' : digits r v = p u := by rw [he,← hg.1 _ hu,number_digits]
      have hb : Consistent m j p ((u,digits r v)::A) := by
        intro w q h
        rcases List.mem_cons.mp h with h|h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact ⟨hu,h'⟩
        exact ha w q h
      exact ih hb (valid _ _ _) (domain_ok hm hg hb (valid _ _ _)) hc.1
    exact ir ha hu (by rw [Nat.testBit_xor,hv,Nat.testBit_two_pow_of_ne he];rfl) hc.2

/- The first parity is normalized to zero. The second message
flips the first bit. Split its candidate mask across small independent
kernel computations to keep peak replay memory low. -/
def fixed (m j t : ℕ) := [(message m j 0,digits (2*t-1) 0)]
def pivot (m j : ℕ) := message m j (2^(m-1))
def blocked (m j t mask : ℕ) :=
  ∀ p, GoodOn (Valid m j) t 1 (2*t-1) p → Consistent m j p (fixed m j t) →
    mask.testBit (number (p (pivot m j))) → False

theorem combine {a b : ℕ} (ha : blocked m j t a) (hb : blocked m j t b) :
    blocked m j t (a ||| b) := by
  intro p hp h h1
  rw [Nat.testBit_or,Bool.or_eq_true] at h1
  exact h1.elim (ha p hp h) (hb p hp h)

theorem checked (hm : 0<m) {c : Tree} {a : ℕ}
    (hc : verify m j t (2*t-1) c (fixed m j t) (pivot m j) a) :
    blocked m j t a := by
  exact fun _ h ha hi => sound hm h c ha (valid _ _ _) hi hc

theorem excluded (hm : 0<m) {a : ℕ} (hc : blocked m j t a)
    (he : domain t (2*t-1) (pivot m j) (fixed m j t) = a) :
    ¬ ∃ p, GoodOn (Valid m j) t 1 (2*t-1) p := by
  rintro ⟨p,hp⟩
  let v := message m j 0
  let q := fun u => diff (p u) (p v)
  have hv : Valid m j v := valid _ _ _
  have hq : GoodOn (Valid m j) t 1 (2*t-1) q := by
    refine ⟨fun u hu => (diff_len ((hp.1 _ hu).trans (hp.1 _ hv).symm)).trans (hp.1 _ hu),?_⟩
    intro a b ha hb hn
    have h := hp.2 a b ha hb hn
    have hl := ha.1.trans hb.1.symm
    rw [dist_append hl] at h ⊢
    unfold q
    rw [cancel_diff ((hp.1 _ ha).trans (hp.1 _ hv).symm)
      ((hp.1 _ hb).trans (hp.1 _ hv).symm)]
    exact h
  have hb : Consistent m j q (fixed m j t) := by
    have h : digits (2*t-1) 0 = q v := by
      have h0 : number (q v) = 0 := by rw [show q v = zeros (p v).length from diff_self _,number_zero]
      exact (show digits (2*t-1) 0 = digits (q v).length (number (q v)) by rw [h0,hq.1 _ hv]).trans
        (number_digits _)
    intro x y hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hh)
    exact ⟨hv,h⟩
  exact hc q hq hb (by rw [← he]; exact domain_ok hm hq hb (valid m j _))

theorem missing (hm : 0<m) (hj : j<m) {a : ℕ} (hc : blocked m j t a)
    (he : domain t (2*t-1) (pivot m j) (fixed m j t) = a) : Missing m j t := by
  rintro ⟨p,hp⟩
  have h (u : Word) (hu : Valid m j u) : u.length=m ∧ FixedZero j u :=
    ⟨hu.1,hu.2 hj⟩
  exact excluded hm hc he ⟨p,fun u hu => hp.1 _ (h u hu),
    fun u v hu hv => hp.2 u v (h _ hu) (h _ hv)⟩

open Tree

/- Length 5, radius 2. -/

def tree52_0 : Tree :=
  (fork 5 17 (fork 2 18 (fork 3 24 (fork 2 26 (fork 4 2 (fork 6 19 (fork 7 3 (fork 1 1 leaf leaf) leaf) leaf)
  leaf) (fork 6 8 (fork 3 20 leaf leaf) leaf)) leaf) (fork 6 1 (fork 3 18 (fork 3 19 (fork 0 22 (fork 4 21
  (fork 1 25 (fork 0 24 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 6 24 (fork 3 8 (fork 5 20 (fork
  1 28 (fork 4 21 (fork 2 17 (fork 5 18 leaf leaf) leaf) leaf) leaf) (fork 6 25 (fork 0 26 (fork 5 10 leaf
  leaf) (fork 4 26 (fork 5 10 leaf leaf) leaf)) leaf)) (fork 5 8 (fork 3 20 (fork 1 28 (fork 2 21 (fork 4 17
  (fork 3 1 (fork 5 25 (fork 0 26 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 7 17 (fork 2 24
  (fork 2 1 (fork 5 25 (fork 1 9 (fork 6 8 (fork 5 21 (fork 4 18 (fork 1 20 (fork 1 28 (fork 1 12 leaf leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) (fork 7 3 (fork 1 2 (fork 6 18 leaf leaf) (fork 2 8 (fork 5 9 leaf (fork
  7 9 (fork 4 11 (fork 1 12 (fork 2 25 (fork 5 10 (fork 4 26 leaf leaf) leaf) leaf) leaf) leaf) leaf)) leaf))
  leaf)) (fork 4 8 (fork 3 25 (fork 1 18 (fork 1 20 (fork 1 9 (fork 6 1 (fork 5 22 (fork 6 6 leaf leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf)) (fork 4 1 (fork 3 25 (fork 1 9 (fork 6 3 (fork 5 2 (fork 6 5 leaf leaf)
  leaf) leaf) leaf) leaf) leaf)) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass52_0 : blocked 5 5 2 224 :=
  checked (c := tree52_0) (by decide) (by decide +kernel)

theorem passed52 : blocked 5 5 2 224 :=
  pass52_0

/- Length 6, radius 2. -/

def tree62_0 : Tree :=
  (fork 5 33 (fork 2 34 (fork 3 48 (fork 2 50 (fork 4 35 (fork 7 1 (fork 5 3 (fork 2 2 leaf leaf) leaf) leaf)
  leaf) (fork 6 50 (fork 0 40 (fork 3 16 leaf leaf) leaf) leaf)) leaf) (fork 6 34 (fork 3 1 (fork 3 35 (fork 0
  41 (fork 1 40 (fork 2 48 (fork 6 49 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 6 48 (fork 3 56
  (fork 4 50 (fork 0 49 leaf (fork 5 34 leaf leaf)) (fork 5 16 (fork 6 24 (fork 3 8 (fork 6 40 (fork 1 33
  (fork 3 41 (fork 4 1 (fork 5 9 leaf leaf) leaf) (fork 5 34 leaf leaf)) leaf) leaf) leaf) leaf) leaf)) (fork
  5 16 (fork 3 56 (fork 2 50 (fork 0 34 (fork 3 40 (fork 1 33 (fork 5 41 leaf leaf) leaf) leaf) leaf) leaf)
  leaf) leaf)) (fork 7 33 (fork 2 48 (fork 2 34 (fork 1 50 (fork 4 56 (fork 1 58 (fork 7 2 (fork 6 42 (fork 2
  10 (fork 5 3 (fork 3 35 (fork 5 1 leaf leaf) leaf) leaf) leaf) leaf) leaf) (fork 5 16 (fork 7 24 (fork 2 17
  (fork 4 41 (fork 1 35 (fork 5 40 (fork 4 8 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)) leaf) (fork 4 50
  (fork 1 49 leaf leaf) leaf)) (fork 4 34 (fork 1 50 (fork 2 40 (fork 1 41 (fork 4 42 (fork 6 8 (fork 7 9 leaf
  leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 4 1 (fork 3 17 (fork 6 3 (fork 5 35 (fork 2 41 (fork 1 49
  leaf leaf) leaf) leaf) leaf) leaf) leaf)) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass62_0 : blocked 6 3 2 224 :=
  checked (c := tree62_0) (by decide) (by decide +kernel)

theorem passed62 : blocked 6 3 2 224 :=
  pass62_0

/- Length 7, radius 3. -/

def tree73_0 : Tree :=
  (fork 21 65 (fork 10 66 (fork 15 2 (fork 21 3 (fork 10 67 (fork 28 70 (fork 16 6 (fork 10 98 (fork 2 96 leaf
  leaf) leaf) leaf) (fork 31 1 (fork 21 33 (fork 30 96 (fork 10 98 leaf leaf) leaf) leaf) leaf)) (fork 26 67
  leaf leaf)) (fork 25 3 (fork 22 67 leaf leaf) leaf)) leaf) (fork 14 1 (fork 21 66 (fork 11 3 (fork 14 2
  (fork 21 7 (fork 3 6 (fork 14 5 (fork 3 4 leaf (fork 11 4 leaf leaf)) (fork 30 70 (fork 4 68 (fork 11 4
  (fork 21 5 leaf leaf) leaf) leaf) leaf)) (fork 27 6 (fork 14 4 (fork 21 5 leaf leaf) leaf) leaf)) leaf)
  (fork 30 2 (fork 21 67 (fork 3 33 (fork 3 32 (fork 22 96 leaf leaf) leaf) leaf) leaf) leaf)) (fork 24 2
  (fork 13 3 leaf leaf) leaf)) (fork 27 33 leaf leaf)) (fork 26 1 (fork 13 66 (fork 15 67 (fork 3 3 (fork 22
  33 leaf leaf) leaf) leaf) (fork 15 97 (fork 4 96 (fork 11 66 (fork 12 67 (fork 3 70 (fork 31 71 (fork 16 68
  (fork 6 69 (fork 9 6 (fork 10 2 (fork 25 3 (fork 22 4 (fork 19 100 (fork 24 84 leaf leaf) leaf) leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 30 1 (fork 11 66 leaf leaf) leaf))))
  (fork 22 65 (fork 9 66 (fork 12 1 (fork 23 67 (fork 28 69 (fork 2 5 (fork 28 3 (fork 9 2 (fork 22 4 (fork 23
  68 leaf leaf) leaf) (fork 10 2 (fork 23 4 (fork 23 68 leaf leaf) leaf) leaf)) leaf) leaf) leaf) (fork 31 67
  (fork 19 70 (fork 7 71 (fork 24 68 (fork 29 4 (fork 11 3 (fork 5 96 (fork 27 2 leaf leaf) leaf) leaf) leaf)
  leaf) leaf) leaf) leaf)) leaf) (fork 11 1 (fork 21 97 (fork 24 69 (fork 4 68 (fork 25 4 (fork 15 96 (fork 13
  66 leaf leaf) leaf) leaf) leaf) leaf) (fork 29 97 (fork 4 33 (fork 18 49 (fork 1 113 (fork 23 17 (fork 14 48
  (fork 28 16 (fork 19 32 (fork 15 96 (fork 25 53 (fork 27 51 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)
  leaf) leaf) leaf) leaf)) (fork 13 66 (fork 27 2 leaf leaf) (fork 25 1 (fork 15 66 (fork 12 67 (fork 3 70
  (fork 31 71 (fork 16 68 (fork 5 69 (fork 10 6 (fork 9 4 (fork 19 5 (fork 28 85 (fork 23 101 leaf leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) (fork 27 1 (fork 13 97 (fork 2 66 (fork 5 67 (fork 8
  69 leaf leaf) leaf) leaf) leaf) (fork 29 1 (fork 11 66 leaf leaf) leaf)))))) (fork 23 65 (fork 10 66 (fork
  13 1 (fork 21 97 leaf (fork 23 33 (fork 28 3 (fork 10 2 (fork 23 6 (fork 10 70 (fork 16 68 (fork 13 4 (fork
  23 5 (fork 28 69 leaf leaf) leaf) leaf) leaf) (fork 26 70 leaf leaf)) leaf) (fork 26 67 leaf leaf)) leaf)
  (fork 31 3 (fork 10 67 leaf leaf) leaf))) (fork 28 2 leaf leaf)) (fork 12 1 (fork 23 33 (fork 26 66 (fork 9
  3 (fork 14 2 (fork 19 67 (fork 25 99 (fork 20 96 (fork 14 32 leaf leaf) leaf) leaf) leaf) leaf) (fork 26 2
  (fork 15 3 leaf leaf) leaf)) leaf) (fork 27 97 (fork 17 66 (fork 9 67 (fork 18 3 (fork 5 2 (fork 30 5 (fork
  20 70 (fork 6 6 (fork 17 82 (fork 20 98 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf))
  (fork 26 1 (fork 13 66 (fork 9 67 (fork 4 70 (fork 16 71 (fork 29 68 (fork 14 6 (fork 7 2 (fork 30 3 (fork
  19 4 (fork 25 86 (fork 27 102 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) (fork 15 67
  (fork 4 3 (fork 25 2 (fork 22 5 (fork 28 7 (fork 10 35 leaf leaf) leaf) leaf) (fork 26 99 (fork 9 97 (fork 4
  96 leaf leaf) (fork 17 97 (fork 4 96 leaf leaf) leaf)) leaf)) (fork 9 3 leaf leaf)) leaf)) (fork 28 1 (fork
  11 66 (fork 9 67 (fork 2 70 (fork 16 71 (fork 27 69 (fork 5 5 (fork 18 6 (fork 7 2 (fork 30 3 (fork 21 4
  (fork 25 82 (fork 4 86 (fork 29 7 (fork 12 87 (fork 22 103 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf)))) (fork 26 96 (fork 13 97 (fork 6 65 (fork 13 1 (fork
  27 66 (fork 7 98 (fork 16 2 (fork 26 3 (fork 13 82 (fork 12 81 leaf leaf) leaf) leaf) leaf) (fork 23 2 leaf
  leaf)) leaf) (fork 21 66 leaf leaf)) (fork 22 98 (fork 19 66 leaf leaf) leaf)) (fork 15 97 (fork 4 65 (fork
  15 1 leaf (fork 23 1 leaf leaf)) (fork 20 32 (fork 25 100 (fork 2 36 (fork 20 101 (fork 9 99 (fork 2 98
  (fork 2 34 (fork 20 35 (fork 3 37 (fork 31 1 (fork 13 65 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf)
  leaf) leaf) (fork 26 100 (fork 2 36 (fork 21 4 (fork 30 37 (fork 8 68 leaf leaf) leaf) (fork 23 4 (fork 13
  37 (fork 8 38 (fork 1 102 leaf leaf) leaf) leaf) leaf)) (fork 17 36 leaf leaf)) leaf)) leaf)) (fork 21 32
  (fork 11 97 (fork 14 98 leaf leaf) (fork 15 80 (fork 9 112 (fork 6 48 (fork 28 16 (fork 19 49 (fork 1 17
  (fork 14 113 (fork 27 114 (fork 16 50 (fork 10 18 (fork 5 19 (fork 24 21 leaf leaf) leaf) leaf) leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 23 32 (fork 13 80 leaf leaf) leaf)))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass73_0 : blocked 7 3 3 81788928 :=
  checked (c := tree73_0) (by decide) (by decide +kernel)

def tree73_1 : Tree :=
  (fork 27 96 (fork 13 80 (fork 6 65 (fork 12 81 (fork 17 16 (fork 27 82 leaf leaf) leaf) (fork 20 97 (fork 2
  1 (fork 15 66 leaf leaf) leaf) leaf)) (fork 20 16 (fork 11 48 (fork 30 112 leaf leaf) leaf) (fork 22 65
  (fork 12 16 (fork 11 81 (fork 1 82 leaf leaf) leaf) leaf) leaf))) (fork 14 80 (fork 5 32 (fork 19 33 (fork
  28 48 (fork 10 16 (fork 19 112 leaf (fork 31 49 (fork 1 17 (fork 20 81 leaf leaf) leaf) leaf)) (fork 14 49
  (fork 1 97 (fork 21 99 leaf leaf) leaf) leaf)) leaf) (fork 25 97 (fork 5 98 (fork 16 34 (fork 7 65 (fork 14
  1 (fork 27 82 (fork 10 2 (fork 29 18 leaf leaf) leaf) leaf) (fork 22 33 leaf leaf)) leaf) leaf) (fork 21 99
  (fork 3 100 (fork 3 68 (fork 20 4 leaf (fork 22 65 (fork 12 1 (fork 27 33 leaf leaf) leaf) leaf)) (fork 16
  101 leaf leaf)) leaf) leaf)) (fork 27 33 (fork 20 48 (fork 14 49 (fork 1 97 (fork 21 65 (fork 6 1 (fork 27
  81 leaf leaf) (fork 14 1 (fork 27 81 leaf leaf) leaf)) leaf) leaf) leaf) leaf) leaf))) (fork 20 16 (fork 11
  48 (fork 30 32 (fork 19 33 leaf leaf) leaf) leaf) leaf)) (fork 20 32 (fork 11 97 leaf (fork 15 97 (fork 9 33
  (fork 18 65 (fork 6 1 (fork 29 49 (fork 12 48 (fork 17 37 (fork 5 35 leaf leaf) leaf) leaf) leaf) leaf)
  leaf) leaf) leaf)) (fork 22 32 (fork 11 33 (fork 28 1 (fork 11 65 (fork 22 97 (fork 29 98 leaf leaf) leaf)
  (fork 15 65 leaf leaf)) leaf) (fork 13 33 leaf leaf)) leaf)))) (fork 29 65 (fork 6 66 (fork 11 1 (fork 29 33
  (fork 11 32 (fork 30 96 leaf leaf) (fork 18 96 (fork 14 32 (fork 25 97 (fork 19 99 (fork 5 3 (fork 14 2 leaf
  leaf) leaf) leaf) leaf) leaf) leaf)) leaf) leaf) (fork 10 66 (fork 7 2 (fork 25 3 (fork 14 1 (fork 21 33
  leaf (fork 29 67 (fork 19 99 (fork 4 33 (fork 22 35 (fork 5 32 (fork 27 34 leaf leaf) leaf) leaf) leaf)
  (fork 20 70 leaf leaf)) leaf)) leaf) (fork 29 3 (fork 10 67 (fork 20 70 (fork 24 6 (fork 14 68 (fork 7 69
  leaf leaf) leaf) leaf) (fork 23 1 (fork 29 35 (fork 1 33 (fork 22 32 (fork 27 96 leaf leaf) leaf) leaf)
  leaf) leaf)) leaf) leaf)) leaf) (fork 18 1 (fork 13 97 (fork 7 81 (fork 8 80 (fork 7 33 (fork 6 96 (fork 10
  16 (fork 29 17 leaf leaf) (fork 18 16 (fork 29 17 leaf leaf) leaf)) leaf) leaf) leaf) leaf) (fork 15 97
  (fork 4 96 (fork 11 66 (fork 7 33 (fork 25 32 (fork 22 49 (fork 10 48 (fork 5 37 (fork 3 35 leaf leaf) leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) leaf)) (fork 22 66 (fork 11 1 (fork 13 33 (fork 27 32 leaf leaf) leaf)
  leaf) leaf)))) (fork 30 96 (fork 11 97 (fork 4 65 (fork 9 1 (fork 23 66 (fork 19 98 leaf leaf) (fork 31 3
  (fork 9 2 (fork 22 66 leaf (fork 30 66 leaf leaf)) (fork 10 67 (fork 20 99 leaf leaf) leaf)) leaf)) (fork 11
  1 (fork 29 99 (fork 17 66 (fork 5 67 (fork 4 3 leaf leaf) leaf) (fork 18 67 (fork 4 3 leaf leaf) leaf))
  leaf) (fork 19 1 leaf leaf))) (fork 20 65 (fork 9 1 (fork 31 99 (fork 2 3 (fork 9 67 (fork 20 2 (fork 30 66
  leaf leaf) leaf) leaf) leaf) leaf) (fork 11 1 leaf leaf)) leaf)) (fork 13 80 (fork 7 16 (fork 25 48 (fork 10
  32 (fork 19 112 (fork 20 49 (fork 31 113 (fork 1 114 (fork 27 97 (fork 24 51 (fork 16 50 (fork 5 17 (fork 12
  1 (fork 21 65 (fork 11 53 (fork 6 33 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf)
  leaf) (fork 18 32 leaf (fork 20 112 leaf leaf))) (fork 26 112 (fork 20 48 (fork 9 49 leaf leaf) (fork 23 48
  (fork 9 32 (fork 26 97 leaf leaf) (fork 13 49 leaf leaf)) leaf)) leaf)) (fork 17 16 (fork 11 48 leaf leaf)
  (fork 19 16 leaf leaf))) (fork 19 32 (fork 13 80 (fork 7 112 (fork 10 48 (fork 20 16 (fork 25 49 (fork 3 17
  (fork 14 51 leaf leaf) (fork 31 33 (fork 6 51 (fork 1 50 leaf leaf) leaf) leaf)) leaf) leaf) leaf) leaf)
  leaf) (fork 21 32 (fork 11 80 (fork 7 112 (fork 12 48 (fork 17 16 (fork 26 49 leaf leaf) (fork 18 16 (fork
  25 49 (fork 5 17 (fork 14 81 (fork 16 65 (fork 9 1 (fork 23 82 (fork 10 18 (fork 20 19 (fork 3 21 leaf leaf)
  leaf) leaf) leaf) leaf) leaf) leaf) (fork 31 33 (fork 6 1 (fork 11 65 (fork 21 66 leaf leaf) (fork 13 65
  (fork 19 113 (fork 1 17 (fork 20 53 (fork 8 51 leaf leaf) leaf) leaf) leaf) leaf)) leaf) leaf)) leaf) leaf))
  leaf) leaf) (fork 15 80 (fork 9 112 (fork 10 48 (fork 20 81 leaf (fork 21 16 (fork 30 49 (fork 24 33 leaf
  leaf) leaf) leaf)) leaf) leaf) leaf)) leaf)))) (fork 31 65 (fork 10 66 (fork 5 96 (fork 10 80 (fork 5 81
  (fork 16 82 (fork 14 83 (fork 27 16 (fork 31 17 leaf leaf) leaf) leaf) leaf) (fork 20 16 (fork 15 82 leaf
  leaf) leaf)) (fork 18 98 (fork 8 97 (fork 5 32 (fork 15 112 (fork 5 33 (fork 20 1 (fork 31 3 (fork 10 2
  (fork 31 34 leaf leaf) leaf) leaf) leaf) leaf) leaf) leaf) leaf) (fork 20 32 (fork 15 33 leaf leaf) leaf)))
  (fork 20 2 (fork 15 3 (fork 26 1 (fork 23 5 (fork 12 67 (fork 5 99 leaf leaf) leaf) leaf) leaf) leaf) leaf))
  (fork 18 1 (fork 13 97 (fork 25 33 (fork 6 49 (fork 28 113 (fork 3 17 (fork 23 16 (fork 26 3 (fork 27 2 leaf
  leaf) leaf) leaf) leaf) leaf) leaf) leaf) (fork 15 33 (fork 25 32 (fork 22 96 leaf leaf) (fork 28 96 (fork
  10 32 (fork 23 80 (fork 5 97 (fork 5 49 leaf leaf) leaf) leaf) (fork 18 32 leaf leaf)) leaf)) leaf)) (fork
  20 1 (fork 11 97 (fork 25 66 (fork 9 67 (fork 2 69 leaf leaf) leaf) leaf) (fork 15 97 (fork 2 96 leaf (fork
  25 96 (fork 18 33 (fork 25 32 leaf leaf) (fork 20 32 (fork 11 33 leaf (fork 15 33 (fork 26 3 (fork 21 35
  leaf (fork 22 67 (fork 9 35 leaf leaf) leaf)) leaf) leaf)) leaf)) leaf)) leaf)) leaf))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass73_1 : blocked 7 3 3 3892314112 :=
  checked (c := tree73_1) (by decide) (by decide +kernel)

theorem passed73 : blocked 7 3 3 3974103040 :=
  (combine pass73_0 pass73_1)

/- Length 8, radius 4. -/

def tree84_0 : Tree :=
  (fork 85 129 (fork 42 130 (fork 63 134 (fork 112 131 (fork 127 133 leaf leaf) leaf) leaf) (fork 46 130 (fork
  59 1 (fork 85 65 (fork 122 192 (fork 46 3 (fork 46 2 (fork 85 67 leaf leaf) leaf) leaf) leaf) (fork 117 131
  (fork 99 3 leaf leaf) leaf)) (fork 120 2 leaf leaf)) (fork 58 130 (fork 47 1 (fork 85 3 (fork 58 2 (fork 85
  194 (fork 98 192 leaf leaf) leaf) (fork 122 2 (fork 85 194 leaf leaf) leaf)) (fork 87 193 (fork 105 192 leaf
  (fork 108 161 leaf leaf)) leaf)) leaf) (fork 62 1 (fork 85 130 (fork 43 3 (fork 62 2 (fork 85 194 (fork 120
  192 leaf leaf) leaf) (fork 126 2 (fork 85 194 leaf leaf) leaf)) (fork 104 2 (fork 53 3 leaf leaf) leaf))
  (fork 107 65 leaf leaf)) (fork 106 130 (fork 60 134 leaf (fork 63 1 (fork 53 131 (fork 15 133 leaf leaf)
  leaf) leaf)) (fork 110 130 (fork 59 1 (fork 53 193 (fork 11 161 leaf (fork 27 133 leaf leaf)) leaf) leaf)
  (fork 122 1 (fork 45 130 leaf (fork 47 65 leaf leaf)) (fork 126 1 (fork 43 65 leaf leaf) leaf)))))))) (fork
  86 129 (fork 41 130 (fork 60 1 (fork 87 131 (fork 124 133 leaf leaf) (fork 95 131 (fork 115 133 leaf leaf)
  (fork 119 131 leaf leaf))) leaf) (fork 43 130 (fork 29 1 (fork 117 65 leaf leaf) (fork 60 1 (fork 85 133
  leaf (fork 117 65 leaf leaf)) (fork 125 2 leaf leaf))) (fork 45 130 (fork 27 2 (fork 117 131 leaf (fork 118
  131 leaf leaf)) (fork 123 2 leaf leaf)) (fork 57 1 (fork 87 131 (fork 99 130 (fork 44 133 leaf (fork 99 2
  leaf leaf)) (fork 108 133 leaf leaf)) (fork 111 65 leaf leaf)) (fork 59 1 (fork 85 65 (fork 110 193 (fork 98
  192 (fork 61 64 leaf leaf) (fork 104 161 leaf leaf)) leaf) (fork 109 65 leaf leaf)) (fork 61 1 (fork 87 65
  (fork 106 97 leaf leaf) (fork 107 65 leaf leaf)) (fork 105 1 (fork 55 131 leaf (fork 63 65 leaf leaf)) (fork
  107 1 (fork 53 131 leaf (fork 61 65 leaf leaf)) (fork 109 1 (fork 55 193 (fork 10 133 leaf leaf) (fork 59 65
  leaf leaf)) (fork 121 1 (fork 47 65 leaf leaf) (fork 123 1 (fork 45 65 leaf leaf) (fork 125 1 (fork 43 65
  leaf leaf) leaf)))))))))))) (fork 87 129 (fork 42 130 (fork 61 134 (fork 100 6 (fork 27 2 (fork 86 7 leaf
  leaf) leaf) (fork 112 131 (fork 125 135 leaf leaf) leaf)) (fork 124 2 leaf leaf)) (fork 44 131 (fork 114 1
  (fork 87 3 (fork 41 133 leaf (fork 45 2 leaf leaf)) (fork 91 133 leaf leaf)) (fork 121 1 (fork 87 3 (fork 46
  67 (fork 5 2 (fork 83 66 (fork 120 99 leaf leaf) leaf) leaf) leaf) leaf) (fork 122 1 (fork 87 3 (fork 45 67
  leaf leaf) leaf) leaf))) (fork 58 130 (fork 45 1 (fork 85 193 (fork 99 133 leaf leaf) (fork 87 3 (fork 58 2
  (fork 87 194 (fork 98 192 leaf leaf) leaf) (fork 122 2 (fork 87 194 leaf leaf) leaf)) leaf)) (fork 108 2
  (fork 55 3 (fork 90 1 leaf leaf) leaf) leaf)) (fork 60 1 (fork 87 65 (fork 106 161 (fork 9 33 leaf (fork 113
  193 (fork 11 97 (fork 33 96 (fork 124 113 leaf leaf) leaf) (fork 106 192 (fork 61 195 leaf leaf) leaf))
  leaf)) leaf) (fork 107 65 leaf leaf)) (fork 106 130 (fork 57 1 (fork 55 134 (fork 76 6 leaf leaf) leaf)
  (fork 60 1 (fork 55 134 (fork 97 6 (fork 27 2 (fork 86 3 leaf leaf) leaf) leaf) leaf) (fork 61 1 (fork 55
  133 leaf leaf) leaf))) (fork 108 1 (fork 55 131 (fork 26 3 (fork 77 2 (fork 118 130 leaf leaf) (fork 109 2
  leaf leaf)) leaf) (fork 59 65 leaf leaf)) (fork 122 1 (fork 45 5 leaf (fork 47 130 leaf leaf)) (fork 124 1
  (fork 43 65 leaf leaf) leaf)))))))) (fork 90 129 (fork 37 130 leaf (fork 39 130 (fork 113 2 leaf leaf) (fork
  45 130 (fork 23 1 (fork 91 131 (fork 116 133 leaf (fork 119 135 leaf leaf)) (fork 123 193 leaf leaf)) (fork
  119 2 leaf leaf)) (fork 47 1 (fork 85 65 leaf (fork 117 5 leaf leaf)) (fork 53 130 (fork 111 2 leaf leaf)
  (fork 55 1 (fork 93 65 leaf (fork 109 65 leaf leaf)) (fork 101 1 (fork 59 130 leaf (fork 63 65 leaf leaf))
  (fork 103 1 (fork 61 65 leaf leaf) (fork 109 1 (fork 55 5 leaf (fork 59 193 (fork 20 161 leaf leaf) leaf))
  (fork 111 1 (fork 53 65 leaf leaf) (fork 117 1 (fork 43 130 leaf (fork 47 65 leaf leaf)) (fork 119 1 (fork
  45 5 leaf leaf) leaf)))))))))))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass84_0 : blocked 8 4 4 1508739422879057210033307648 :=
  checked (c := tree84_0) (by decide) (by decide +kernel)

def tree84_1 : Tree :=
  (fork 91 129 (fork 38 130 leaf (fork 44 130 (fork 22 1 (fork 91 3 (fork 37 2 leaf (fork 45 2 leaf leaf))
  (fork 123 131 (fork 70 3 (fork 45 2 leaf leaf) leaf) leaf)) (fork 118 2 leaf leaf)) (fork 46 130 (fork 53
  134 leaf (fork 116 2 leaf leaf)) (fork 52 130 (fork 110 134 leaf leaf) (fork 54 130 (fork 45 1 (fork 91 133
  (fork 104 5 leaf leaf) (fork 107 133 leaf leaf)) (fork 108 2 (fork 59 3 (fork 86 1 leaf leaf) leaf) leaf))
  (fork 102 1 (fork 59 131 (fork 13 133 leaf (fork 45 133 leaf leaf)) (fork 61 65 leaf leaf)) (fork 108 1
  (fork 55 65 leaf (fork 59 131 (fork 22 3 (fork 77 2 (fork 122 130 leaf leaf) (fork 109 2 leaf leaf)) leaf)
  leaf)) (fork 110 1 (fork 53 65 leaf (fork 59 131 (fork 20 3 (fork 110 195 (fork 33 193 (fork 20 192 leaf
  leaf) leaf) leaf) (fork 37 3 leaf leaf)) leaf)) (fork 116 1 (fork 43 130 leaf (fork 47 65 leaf leaf)) (fork
  118 1 (fork 43 65 leaf (fork 45 65 leaf leaf)) leaf)))))))))) (fork 93 129 (fork 38 130 (fork 51 1 (fork 91
  131 leaf (fork 93 3 (fork 46 2 (fork 89 134 leaf leaf) (fork 106 131 leaf leaf)) (fork 125 3 (fork 46 131
  leaf (fork 86 131 (fork 11 67 leaf leaf) leaf)) leaf))) leaf) (fork 42 130 (fork 55 134 (fork 100 6 (fork 27
  2 (fork 77 198 leaf leaf) leaf) (fork 120 6 (fork 45 2 leaf leaf) leaf)) leaf) (fork 50 130 (fork 39 1 (fork
  93 65 (fork 102 192 (fork 58 3 (fork 58 2 (fork 77 194 leaf leaf) leaf) leaf) leaf) (fork 95 65 leaf (fork
  109 65 leaf leaf))) (fork 104 2 (fork 61 3 (fork 86 1 leaf leaf) (fork 63 3 leaf leaf)) leaf)) (fork 54 130
  (fork 43 1 (fork 93 3 (fork 54 2 (fork 93 194 (fork 112 162 leaf leaf) leaf) (fork 118 2 (fork 93 194 leaf
  leaf) leaf)) (fork 109 193 (fork 11 161 leaf leaf) leaf)) (fork 104 2 (fork 61 3 (fork 86 1 leaf leaf) leaf)
  leaf)) (fork 102 1 (fork 59 65 leaf (fork 61 131 (fork 11 133 leaf (fork 43 145 (fork 24 17 leaf leaf)
  leaf)) leaf)) (fork 106 1 (fork 53 65 leaf (fork 55 65 leaf (fork 61 131 (fork 39 3 leaf leaf) (fork 63 65
  leaf leaf)))) (fork 114 1 (fork 45 131 (fork 11 133 leaf leaf) (fork 47 65 leaf leaf)) (fork 118 130 (fork
  43 1 leaf leaf) leaf)))))))) (fork 94 129 (fork 37 130 (fork 115 2 leaf leaf) (fork 41 130 (fork 52 1 (fork
  87 193 (fork 98 133 leaf leaf) (fork 95 65 (fork 114 133 leaf (fork 116 145 (fork 98 131 (fork 116 133 leaf
  leaf) leaf) leaf)) (fork 127 193 (fork 20 131 (fork 100 3 leaf leaf) leaf) leaf))) (fork 115 2 leaf leaf))
  (fork 43 1 (fork 85 65 leaf (fork 93 193 (fork 114 192 leaf leaf) (fork 117 5 leaf (fork 125 65 leaf
  leaf)))) (fork 51 1 (fork 93 193 (fork 104 161 leaf (fork 106 145 (fork 12 144 leaf leaf) leaf)) (fork 109
  65 leaf leaf)) (fork 53 130 (fork 99 2 leaf (fork 107 2 leaf leaf)) (fork 101 1 (fork 59 65 leaf (fork 63
  130 leaf leaf)) (fork 105 1 (fork 55 65 leaf (fork 63 193 (fork 20 130 (fork 52 65 (fork 84 145 (fork 34 81
  leaf leaf) leaf) leaf) leaf) leaf)) (fork 107 1 (fork 53 65 leaf (fork 61 131 leaf leaf)) (fork 115 1 (fork
  45 65 leaf leaf) (fork 117 130 (fork 43 1 leaf leaf) leaf)))))))))) (fork 95 129 (fork 42 130 (fork 53 134
  (fork 120 6 (fork 46 2 leaf (fork 47 2 leaf leaf)) leaf) (fork 116 2 leaf leaf)) (fork 50 1 (fork 93 65
  (fork 102 192 (fork 53 193 (fork 104 161 leaf leaf) (fork 58 193 leaf leaf)) leaf) (fork 95 65 leaf (fork
  109 65 leaf (fork 111 131 leaf leaf)))) (fork 52 130 (fork 41 1 (fork 91 3 (fork 54 2 leaf (fork 118 2 leaf
  leaf)) (fork 95 3 (fork 54 2 leaf leaf) (fork 111 193 leaf leaf))) (fork 98 2 (fork 63 3 leaf leaf) (fork
  106 2 (fork 63 3 leaf leaf) leaf))) (fork 106 130 (fork 37 134 (fork 112 6 (fork 27 2 leaf leaf) leaf) (fork
  52 1 (fork 63 134 (fork 97 6 leaf leaf) leaf) (fork 53 133 leaf leaf))) (fork 114 1 (fork 45 65 leaf (fork
  47 131 leaf leaf)) (fork 116 1 (fork 43 65 leaf (fork 47 130 leaf leaf)) leaf)))))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass84_1 : blocked 8 4 4 71800522278552055944149204992 :=
  checked (c := tree84_1) (by decide) (by decide +kernel)

def tree84_2 : Tree :=
  (fork 106 192 (fork 53 193 (fork 30 194 (fork 67 130 leaf leaf) (fork 88 160 (fork 31 129 (fork 53 161 leaf
  leaf) (fork 71 32 leaf (fork 95 32 leaf leaf))) (fork 94 194 (fork 67 130 leaf leaf) leaf))) (fork 55 193
  (fork 28 129 (fork 55 1 leaf (fork 87 1 leaf leaf)) (fork 76 1 (fork 43 129 leaf (fork 123 129 (fork 21 160
  leaf leaf) leaf)) (fork 88 194 (fork 77 130 leaf (fork 97 64 (fork 77 65 leaf leaf) leaf)) (fork 92 64 (fork
  105 194 leaf (fork 106 194 leaf leaf)) leaf)))) (fork 61 193 (fork 22 194 (fork 67 130 leaf leaf) (fork 70
  194 (fork 83 130 leaf (fork 112 64 (fork 106 66 (fork 15 67 leaf (fork 39 67 leaf leaf)) (fork 107 66 (fork
  38 198 (fork 26 195 leaf leaf) leaf) leaf)) leaf)) (fork 86 194 (fork 67 130 leaf leaf) leaf))) (fork 63 193
  (fork 20 129 (fork 63 1 leaf (fork 95 1 leaf leaf)) (fork 84 64 (fork 105 194 leaf (fork 106 194 leaf leaf))
  leaf)) (fork 85 193 (fork 56 64 (fork 47 65 leaf leaf) (fork 62 64 (fork 43 194 leaf leaf) leaf)) (fork 87
  64 (fork 45 65 leaf (fork 61 65 leaf leaf)) (fork 93 193 (fork 54 64 (fork 43 194 leaf leaf) leaf) (fork 95
  64 (fork 53 65 leaf leaf) leaf)))))))) (fork 107 192 (fork 53 160 (fork 30 161 (fork 33 129 (fork 84 193
  (fork 14 177 leaf leaf) leaf) leaf) (fork 70 32 (fork 43 96 (fork 113 64 leaf (fork 124 64 leaf (fork 125 64
  leaf leaf))) leaf) (fork 86 129 (fork 60 161 leaf leaf) (fork 92 32 (fork 43 176 leaf leaf) (fork 94 176
  leaf leaf))))) (fork 54 160 (fork 29 64 (fork 75 65 (fork 124 96 (fork 54 97 leaf leaf) leaf) (fork 91 65
  (fork 44 194 (fork 69 66 leaf leaf) leaf) (fork 105 65 (fork 92 194 (fork 69 130 leaf leaf) leaf) (fork 107
  65 (fork 92 96 (fork 54 97 leaf leaf) leaf) leaf)))) (fork 92 32 (fork 43 176 leaf leaf) leaf)) (fork 61 193
  (fork 18 129 leaf (fork 22 129 leaf (fork 70 129 (fork 60 1 (fork 107 195 (fork 19 197 leaf leaf) leaf)
  leaf) (fork 82 129 (fork 60 1 leaf leaf) (fork 86 194 leaf (fork 102 129 (fork 60 1 leaf leaf) leaf))))))
  (fork 62 160 (fork 21 64 (fork 75 65 (fork 116 96 (fork 46 97 leaf (fork 62 97 leaf leaf)) leaf) (fork 83 65
  leaf (fork 105 65 (fork 82 96 (fork 62 97 leaf (fork 63 97 leaf leaf)) (fork 84 194 (fork 71 66 leaf leaf)
  leaf)) (fork 107 65 (fork 84 96 (fork 62 97 leaf leaf) leaf) leaf)))) (fork 84 32 (fork 43 161 leaf leaf)
  leaf)) (fork 84 193 (fork 57 64 (fork 47 194 (fork 10 198 leaf leaf) leaf) (fork 63 64 leaf leaf)) (fork 86
  64 (fork 43 65 (fork 124 1 (fork 43 129 (fork 86 193 (fork 125 161 leaf leaf) leaf) (fork 47 129 leaf leaf))
  leaf) (fork 45 65 leaf (fork 59 65 leaf (fork 61 65 leaf leaf)))) (fork 92 64 (fork 43 193 (fork 49 194 leaf
  (fork 113 194 leaf leaf)) (fork 55 65 leaf leaf)) (fork 94 64 (fork 43 65 (fork 116 67 (fork 17 193 (fork
  117 194 leaf leaf) leaf) leaf) (fork 53 65 leaf leaf)) leaf)))))))) (fork 109 129 (fork 22 130 (fork 51 1
  (fork 107 131 leaf (fork 109 65 (fork 59 97 leaf leaf) (fork 125 3 (fork 86 131 (fork 59 67 (fork 5 65 leaf
  leaf) leaf) leaf) leaf))) (fork 59 133 (fork 72 131 (fork 59 132 (fork 51 3 (fork 85 1 leaf (fork 86 2 (fork
  109 19 leaf leaf) leaf)) leaf) leaf) leaf) leaf)) (fork 26 131 (fork 55 3 (fork 89 1 leaf (fork 90 135 (fork
  68 163 (fork 104 67 leaf leaf) leaf) leaf)) (fork 71 1 (fork 109 3 (fork 58 130 leaf leaf) (fork 117 133
  leaf leaf)) (fork 87 1 (fork 109 3 (fork 58 130 leaf leaf) leaf) leaf))) (fork 50 130 (fork 23 1 (fork 93
  193 leaf (fork 109 65 leaf (fork 111 131 (fork 88 3 leaf (fork 91 3 leaf leaf)) leaf))) (fork 27 1 (fork 93
  193 leaf (fork 109 65 leaf (fork 111 3 (fork 53 2 (fork 110 5 (fork 90 133 leaf leaf) leaf) (fork 54 2 (fork
  77 67 (fork 121 66 leaf leaf) (fork 109 194 (fork 80 193 leaf leaf) leaf)) leaf)) leaf))) (fork 88 2 (fork
  45 3 (fork 118 1 leaf leaf) (fork 47 3 leaf leaf)) leaf))) (fork 54 130 (fork 27 1 (fork 93 193 (fork 11 161
  leaf leaf) (fork 109 65 (fork 27 64 (fork 110 192 leaf leaf) (fork 90 161 leaf leaf)) leaf)) (fork 88 2
  (fork 45 3 (fork 118 1 leaf leaf) (fork 47 3 leaf leaf)) leaf)) (fork 58 130 (fork 23 1 (fork 109 65 (fork
  23 64 leaf (fork 86 97 leaf leaf)) (fork 111 193 (fork 81 145 (fork 68 17 leaf leaf) (fork 84 192 (fork 59
  195 (fork 14 64 (fork 109 65 leaf leaf) leaf) leaf) leaf)) leaf)) leaf) (fork 82 130 (fork 55 1 (fork 45 65
  leaf (fork 61 131 leaf leaf)) (fork 59 1 (fork 45 65 leaf (fork 47 133 leaf leaf)) leaf)) (fork 86 130 (fork
  27 1 (fork 45 65 (fork 123 64 leaf leaf) (fork 61 193 (fork 11 161 leaf leaf) leaf)) (fork 51 1 (fork 45 65
  (fork 123 64 leaf leaf) (fork 61 193 (fork 11 161 leaf leaf) leaf)) (fork 59 1 (fork 45 133 leaf leaf)
  leaf))) (fork 90 1 (fork 45 193 (fork 23 192 (fork 58 160 (fork 23 161 leaf leaf) leaf) (fork 119 225 leaf
  leaf)) (fork 47 193 leaf (fork 53 65 leaf (fork 55 65 leaf leaf)))) leaf)))))))) (fork 110 192 (fork 53 193
  (fork 26 129 (fork 53 1 (fork 111 131 (fork 88 195 leaf (fork 91 133 leaf leaf)) leaf) (fork 85 130 leaf
  leaf)) (fork 88 194 (fork 67 130 leaf (fork 99 130 leaf leaf)) (fork 90 194 (fork 99 130 leaf leaf) leaf)))
  (fork 55 193 (fork 26 129 (fork 53 1 (fork 111 131 (fork 88 195 leaf (fork 91 133 leaf leaf)) leaf) (fork 85
  1 leaf leaf)) (fork 28 129 (fork 51 1 leaf (fork 83 1 leaf leaf)) (fork 88 195 (fork 13 129 (fork 51 1 leaf
  leaf) (fork 34 129 (fork 21 130 leaf (fork 53 1 (fork 111 3 (fork 21 131 leaf leaf) leaf) leaf)) leaf))
  (fork 90 194 (fork 77 64 leaf (fork 97 64 (fork 77 130 (fork 27 2 leaf leaf) leaf) leaf)) (fork 92 64 (fork
  105 194 (fork 10 224 (fork 93 1 (fork 43 129 leaf (fork 107 129 (fork 53 130 leaf leaf) leaf)) leaf) leaf)
  (fork 106 194 leaf leaf)) leaf))))) (fork 59 193 (fork 20 64 (fork 77 224 leaf (fork 109 195 (fork 66 65
  (fork 22 67 (fork 67 3 (fork 57 71 leaf leaf) leaf) leaf) leaf) (fork 110 194 (fork 66 198 (fork 13 66 (fork
  23 67 leaf leaf) leaf) leaf) leaf))) (fork 84 194 (fork 97 64 leaf leaf) leaf)) (fork 61 193 (fork 18 129
  (fork 57 1 (fork 111 130 (fork 23 134 (fork 68 131 (fork 83 3 (fork 57 2 leaf leaf) leaf) leaf) (fork 83 2
  leaf leaf)) leaf) (fork 89 130 leaf leaf)) (fork 82 194 (fork 71 130 leaf leaf) leaf)) (fork 83 64 (fork 45
  160 leaf (fork 61 65 leaf leaf)) (fork 85 193 (fork 56 64 (fork 47 194 leaf leaf) (fork 58 64 (fork 47 194
  leaf leaf) (fork 120 64 (fork 43 160 leaf (fork 47 194 leaf leaf)) leaf))) (fork 89 64 (fork 47 224 (fork 50
  208 leaf (fork 52 208 (fork 10 96 (fork 89 32 (fork 110 97 leaf leaf) (fork 90 65 (fork 116 67 leaf leaf)
  leaf)) leaf) leaf)) (fork 55 65 leaf leaf)) (fork 91 64 (fork 45 193 (fork 116 194 leaf leaf) (fork 53 65
  leaf leaf)) leaf)))))))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass84_2 : blocked 8 4 4 2190500237194380405786303138889728 :=
  checked (c := tree84_2) (by decide) (by decide +kernel)

def tree84_3 : Tree :=
  (fork 111 192 (fork 53 160 (fork 26 161 (fork 33 129 (fork 84 162 leaf leaf) leaf) (fork 82 129 (fork 52 32
  (fork 47 96 (fork 121 64 leaf leaf) leaf) leaf) (fork 88 161 leaf (fork 90 176 leaf leaf)))) (fork 54 160
  (fork 88 32 (fork 45 96 (fork 114 33 leaf leaf) leaf) (fork 90 129 (fork 52 161 leaf leaf) leaf)) (fork 58
  160 (fork 21 193 (fork 21 129 (fork 58 161 leaf (fork 90 161 leaf leaf)) (fork 69 64 (fork 111 65 (fork 84
  194 leaf leaf) leaf) (fork 81 129 (fork 26 161 leaf (fork 58 161 leaf leaf)) (fork 85 194 leaf leaf))))
  (fork 84 32 (fork 47 96 (fork 121 64 leaf (fork 122 64 (fork 79 65 leaf leaf) leaf)) leaf) leaf)) (fork 82
  64 (fork 45 65 leaf (fork 47 65 (fork 116 193 (fork 57 129 leaf (fork 121 129 leaf leaf)) leaf) (fork 61 65
  leaf (fork 63 65 leaf leaf)))) (fork 84 193 (fork 57 64 (fork 47 194 (fork 10 224 (fork 57 66 (fork 113 198
  leaf leaf) leaf) leaf) leaf) (fork 59 64 leaf (fork 121 64 (fork 43 160 leaf (fork 47 194 (fork 10 224 (fork
  57 66 (fork 113 2 (fork 94 226 leaf leaf) leaf) leaf) leaf) leaf)) leaf))) (fork 90 64 (fork 45 193 (fork
  113 194 leaf leaf) (fork 47 65 (fork 116 67 (fork 17 193 (fork 117 194 leaf leaf) leaf) leaf) (fork 53 65
  leaf (fork 55 65 leaf leaf)))) leaf)))))) (fork 117 129 (fork 26 130 (fork 44 1 (fork 117 193 (fork 39 161
  (fork 73 192 (fork 90 64 leaf leaf) leaf) (fork 47 192 (fork 90 194 leaf leaf) (fork 79 194 leaf leaf)))
  (fork 119 3 (fork 58 2 (fork 87 134 leaf leaf) (fork 90 2 (fork 119 131 leaf leaf) leaf)) leaf)) (fork 47 1
  (fork 117 3 (fork 27 2 leaf (fork 58 2 (fork 85 131 (fork 79 67 leaf leaf) leaf) (fork 90 2 (fork 117 131
  (fork 47 67 leaf leaf) leaf) leaf))) (fork 119 193 (fork 73 192 leaf (fork 76 192 leaf leaf)) leaf)) leaf))
  (fork 30 130 (fork 43 1 (fork 117 133 (fork 71 131 (fork 43 3 (fork 94 195 leaf leaf) (fork 104 135 (fork 71
  134 (fork 66 6 leaf leaf) leaf) leaf)) (fork 72 132 leaf leaf)) leaf) leaf) (fork 42 130 (fork 31 2 (fork
  101 3 (fork 58 131 (fork 79 135 leaf leaf) leaf) (fork 117 3 (fork 42 131 (fork 92 67 leaf (fork 95 67 leaf
  leaf)) leaf) leaf)) leaf) (fork 46 130 (fork 27 1 (fork 85 65 (fork 122 133 leaf leaf) (fork 117 65 (fork 27
  64 (fork 118 192 leaf leaf) (fork 90 192 (fork 46 64 (fork 117 67 (fork 35 3 leaf leaf) leaf) (fork 47 64
  (fork 117 67 leaf leaf) leaf)) leaf)) leaf)) (fork 88 2 (fork 53 3 (fork 106 131 leaf (fork 110 1 (fork 85
  65 leaf leaf) leaf)) (fork 55 3 (fork 106 131 leaf leaf) leaf)) leaf)) (fork 74 130 (fork 31 134 (fork 36 2
  (fork 105 3 leaf (fork 117 3 (fork 42 1 leaf leaf) leaf)) (fork 80 2 (fork 101 3 (fork 58 1 leaf leaf) (fork
  105 3 leaf (fork 117 3 (fork 42 1 leaf leaf) leaf))) leaf)) (fork 47 1 (fork 53 193 (fork 31 133 leaf leaf)
  (fork 61 193 (fork 19 133 leaf leaf) leaf)) leaf)) (fork 78 1 (fork 53 193 (fork 27 161 leaf (fork 99 130
  (fork 27 133 leaf (fork 43 65 (fork 26 97 leaf (fork 99 64 leaf leaf)) leaf)) leaf)) (fork 59 65 leaf leaf))
  (fork 90 130 (fork 44 1 (fork 53 193 (fork 15 161 leaf (fork 111 161 (fork 9 160 (fork 38 225 leaf leaf)
  leaf) leaf)) (fork 55 193 leaf leaf)) (fork 47 134 leaf leaf)) (fork 94 130 (fork 43 134 leaf leaf)
  leaf)))))))) (fork 118 129 (fork 27 1 (fork 109 65 leaf (fork 117 193 (fork 44 192 (fork 89 64 (fork 55 65
  leaf leaf) (fork 91 64 leaf leaf)) leaf) leaf)) (fork 29 1 (fork 107 65 leaf (fork 119 131 (fork 40 3 leaf
  (fork 75 3 (fork 29 2 (fork 118 130 (fork 43 67 leaf leaf) leaf) leaf) leaf)) leaf)) (fork 41 130 (fork 31 1
  (fork 119 2 (fork 101 3 (fork 58 7 leaf leaf) (fork 117 3 (fork 42 131 (fork 92 67 leaf leaf) leaf) leaf))
  leaf) leaf) (fork 43 130 (fork 29 1 (fork 117 134 (fork 72 6 (fork 39 2 leaf leaf) leaf) leaf) (fork 93 2
  (fork 55 134 leaf leaf) leaf)) (fork 45 130 (fork 27 134 (fork 72 2 (fork 117 6 (fork 62 3 (fork 46 132
  (fork 27 133 (fork 68 4 leaf leaf) leaf) leaf) leaf) (fork 118 6 (fork 37 198 leaf (fork 61 7 leaf leaf))
  leaf)) leaf) (fork 91 2 leaf leaf)) (fork 75 1 (fork 53 193 leaf (fork 61 65 leaf leaf)) (fork 77 1 (fork 55
  193 (fork 26 161 leaf leaf) (fork 59 65 leaf leaf)) (fork 89 1 (fork 47 65 leaf (fork 55 131 (fork 44 133
  leaf leaf) leaf)) (fork 91 1 (fork 45 5 leaf (fork 53 193 (fork 108 131 (fork 40 133 leaf leaf) leaf) leaf))
  (fork 93 130 (fork 43 134 leaf leaf) leaf)))))))))) (fork 119 129 (fork 26 1 (fork 109 65 leaf (fork 111 131
  (fork 73 3 leaf leaf) (fork 117 193 leaf (fork 119 65 (fork 44 97 (fork 73 96 leaf leaf) (fork 45 97 (fork
  98 64 (fork 86 96 leaf leaf) leaf) leaf)) leaf)))) (fork 42 130 (fork 29 134 (fork 68 132 (fork 29 133 leaf
  (fork 30 192 (fork 42 4 (fork 105 6 (fork 51 1 leaf leaf) (fork 115 133 leaf leaf)) (fork 74 194 leaf leaf))
  leaf)) (fork 80 132 (fork 29 133 leaf leaf) leaf)) (fork 92 2 (fork 55 134 leaf leaf) leaf)) (fork 44 130
  (fork 26 134 (fork 73 1 (fork 87 6 leaf (fork 119 6 leaf leaf)) leaf) (fork 90 134 (fork 35 2 (fork 53 6
  leaf leaf) leaf) leaf)) (fork 74 130 (fork 29 134 (fork 38 2 (fork 115 3 leaf (fork 119 6 leaf leaf)) (fork
  80 2 (fork 103 3 (fork 58 1 leaf leaf) (fork 118 6 (fork 43 7 leaf (fork 47 1 (fork 53 5 leaf leaf) (fork 59
  1 leaf leaf))) (fork 119 3 (fork 42 1 leaf leaf) leaf))) leaf)) (fork 45 134 (fork 80 6 (fork 58 2 (fork 119
  3 (fork 90 194 leaf leaf) leaf) (fork 59 1 leaf leaf)) leaf) (fork 60 1 (fork 55 65 (fork 124 134 (fork 89 6
  leaf leaf) leaf) leaf) leaf))) (fork 90 130 (fork 41 1 (fork 53 131 leaf (fork 55 193 (fork 13 133 leaf
  (fork 109 225 leaf leaf)) leaf)) (fork 44 134 (fork 73 6 (fork 31 2 (fork 118 7 leaf leaf) (fork 51 1 leaf
  leaf)) leaf) (fork 45 1 (fork 55 134 (fork 68 133 (fork 17 131 leaf leaf) leaf) leaf) leaf))) (fork 92 1
  (fork 43 65 leaf (fork 55 193 (fork 10 192 leaf (fork 105 192 (fork 92 64 (fork 55 65 (fork 106 194 leaf
  leaf) leaf) leaf) leaf)) leaf)) leaf)))))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass84_3 : blocked 8 4 4 1165670644741068802605096425909911552 :=
  checked (c := tree84_3) (by decide) (by decide +kernel)

def tree84_4 : Tree :=
  (fork 122 192 (fork 45 193 (fork 22 194 (fork 67 130 leaf (fork 72 129 (fork 45 130 (fork 23 2 leaf leaf)
  (fork 77 1 (fork 59 161 leaf leaf) (fork 79 1 leaf leaf))) leaf)) (fork 70 194 (fork 83 66 leaf leaf) (fork
  86 195 (fork 27 64 (fork 115 194 leaf leaf) leaf) leaf))) (fork 47 193 (fork 20 194 (fork 89 64 leaf (fork
  113 130 leaf leaf)) (fork 84 195 (fork 25 64 (fork 122 194 leaf leaf) leaf) leaf)) (fork 53 193 (fork 14 129
  (fork 37 1 (fork 91 133 leaf (fork 123 225 (fork 80 241 leaf leaf) leaf)) (fork 85 1 (fork 59 133 leaf leaf)
  (fork 87 1 leaf leaf))) (fork 78 194 (fork 99 64 leaf leaf) leaf)) (fork 55 193 (fork 28 64 (fork 105 194
  leaf (fork 106 194 leaf leaf)) (fork 76 1 (fork 43 129 leaf (fork 123 129 (fork 21 161 leaf (fork 37 161
  leaf leaf)) leaf)) (fork 92 64 (fork 105 194 leaf (fork 106 194 leaf leaf)) (fork 108 1 (fork 91 129 leaf
  leaf) leaf)))) (fork 77 64 (fork 55 65 leaf (fork 59 160 (fork 23 193 (fork 22 194 leaf (fork 38 194 leaf
  leaf)) leaf) leaf)) (fork 79 64 (fork 53 65 leaf leaf) (fork 85 193 (fork 14 64 (fork 43 194 leaf (fork 59
  194 leaf leaf)) (fork 40 64 (fork 63 65 leaf leaf) (fork 46 64 (fork 59 194 leaf leaf) leaf))) (fork 87 64
  (fork 45 65 leaf (fork 61 65 leaf leaf)) leaf)))))))) (fork 123 192 (fork 45 129 (fork 22 160 leaf (fork 38
  193 (fork 88 1 leaf leaf) (fork 44 130 (fork 22 194 (fork 72 2 (fork 125 134 leaf leaf) leaf) (fork 70 194
  leaf (fork 86 194 leaf leaf))) (fork 46 193 (fork 88 1 (fork 117 65 leaf leaf) leaf) (fork 78 193 leaf (fork
  84 130 leaf (fork 86 130 leaf leaf))))))) (fork 46 160 (fork 21 129 (fork 38 161 (fork 72 162 leaf leaf)
  (fork 44 161 (fork 66 193 (fork 85 1 (fork 123 65 leaf leaf) leaf) leaf) (fork 46 161 leaf (fork 78 161 leaf
  leaf)))) (fork 84 32 (fork 59 96 (fork 110 64 leaf leaf) leaf) leaf)) (fork 54 160 (fork 45 64 (fork 75 65
  leaf (fork 89 96 (fork 102 224 leaf leaf) (fork 91 96 (fork 102 224 (fork 29 32 (fork 83 97 leaf leaf) leaf)
  leaf) (fork 107 65 (fork 92 96 leaf leaf) leaf)))) (fork 76 32 leaf leaf)) (fork 78 64 (fork 53 65 leaf
  (fork 59 65 (fork 84 67 (fork 97 193 (fork 21 194 leaf leaf) leaf) leaf) leaf)) (fork 84 193 (fork 15 64
  (fork 59 194 (fork 97 66 leaf leaf) leaf) (fork 41 64 (fork 63 194 leaf leaf) (fork 47 64 leaf leaf))) (fork
  86 160 (fork 37 64 (fork 59 65 (fork 108 208 (fork 15 193 leaf leaf) leaf) leaf) (fork 44 64 (fork 59 65
  (fork 108 176 (fork 69 48 leaf leaf) leaf) leaf) (fork 45 64 (fork 59 65 (fork 108 176 (fork 72 208 (fork 97
  80 leaf leaf) leaf) leaf) leaf) leaf))) leaf)))))) (fork 125 129 (fork 22 130 (fork 43 1 (fork 109 65 (fork
  59 97 leaf leaf) (fork 125 133 (fork 72 132 (fork 39 5 (fork 35 4 leaf leaf) leaf) leaf) leaf)) leaf) (fork
  38 130 leaf (fork 42 130 (fork 23 134 (fork 68 132 (fork 23 133 leaf leaf) (fork 88 132 (fork 23 133 leaf
  (fork 39 6 leaf leaf)) leaf)) leaf) (fork 74 130 (fork 23 134 (fork 44 132 (fork 23 133 leaf leaf) (fork 56
  132 (fork 23 133 leaf leaf) leaf)) (fork 39 1 (fork 53 193 (fork 103 65 (fork 30 97 leaf leaf) leaf) (fork
  61 65 (fork 22 133 leaf (fork 103 64 leaf leaf)) leaf)) leaf)) (fork 82 130 (fork 39 1 (fork 45 65 leaf
  (fork 61 65 (fork 103 64 leaf leaf) leaf)) (fork 43 1 (fork 61 65 (fork 103 64 leaf leaf) (fork 63 193 leaf
  leaf)) leaf)) (fork 86 130 (fork 43 134 leaf leaf) leaf)))))) (fork 126 192 (fork 43 193 (fork 20 195 (fork
  66 129 (fork 41 131 (fork 20 3 (fork 105 1 leaf leaf) leaf) (fork 43 1 (fork 125 131 (fork 20 3 leaf leaf)
  leaf) leaf)) (fork 113 64 (fork 94 65 leaf (fork 126 194 (fork 66 198 leaf leaf) leaf)) leaf)) (fork 84 195
  leaf leaf)) (fork 45 193 (fork 18 64 (fork 119 224 (fork 91 96 (fork 45 225 leaf leaf) leaf) (fork 123 129
  (fork 37 130 (fork 83 2 leaf leaf) (fork 41 160 (fork 23 96 (fork 45 161 leaf leaf) leaf) leaf)) leaf))
  (fork 82 194 (fork 71 130 leaf leaf) (fork 88 129 (fork 21 1 leaf (fork 37 1 leaf (fork 43 1 (fork 117 65
  leaf leaf) leaf))) leaf))) (fork 53 193 (fork 10 194 (fork 80 64 (fork 111 66 leaf leaf) (fork 99 130 leaf
  leaf)) (fork 74 194 (fork 99 130 leaf leaf) (fork 88 129 (fork 21 1 (fork 111 131 (fork 40 3 leaf leaf)
  leaf) (fork 37 1 leaf (fork 43 1 leaf leaf))) (fork 104 129 (fork 21 1 leaf (fork 37 1 (fork 95 131 leaf
  leaf) (fork 83 1 leaf (fork 85 130 (fork 43 134 leaf leaf) leaf)))) leaf)))) (fork 75 64 (fork 53 65 leaf
  (fork 61 224 leaf leaf)) (fork 83 64 (fork 45 65 leaf (fork 61 224 (fork 42 65 (fork 106 160 (fork 39 96
  (fork 84 208 leaf leaf) leaf) leaf) leaf) leaf)) (fork 85 64 (fork 43 65 leaf (fork 47 224 leaf (fork 59 160
  leaf (fork 63 224 (fork 42 194 leaf leaf) leaf)))) leaf)))))) leaf))))
set_option maxHeartbeats 1500000 in
theorem pass84_4 : blocked 8 4 4 143556623544770914273611162510277214208 :=
  checked (c := tree84_4) (by decide) (by decide +kernel)

def tree84_5 : Tree :=
  (fork 127 129 (fork 42 130 (fork 21 192 (fork 42 160 (fork 21 161 leaf (fork 84 162 leaf leaf)) (fork 74 194
  leaf (fork 82 193 (fork 101 64 (fork 63 65 leaf leaf) leaf) leaf))) (fork 84 2 (fork 63 3 (fork 106 1 (fork
  95 131 (fork 21 67 leaf leaf) leaf) leaf) leaf) leaf)) (fork 74 130 (fork 21 134 (fork 56 132 (fork 21 133
  leaf leaf) leaf) (fork 37 134 (fork 80 162 (fork 30 2 (fork 123 6 leaf leaf) leaf) leaf) (fork 52 1 (fork 63
  65 (fork 101 64 (fork 94 192 leaf leaf) (fork 116 97 (fork 17 193 (fork 101 192 (fork 74 64 leaf (fork 82
  194 leaf leaf)) leaf) (fork 34 192 (fork 74 64 leaf (fork 82 64 (fork 47 96 (fork 89 67 leaf leaf) leaf)
  leaf)) leaf)) leaf)) leaf) leaf))) (fork 82 130 (fork 37 1 (fork 47 65 leaf (fork 63 193 (fork 101 192 (fork
  74 194 leaf (fork 82 194 leaf leaf)) (fork 105 161 (fork 12 160 leaf leaf) leaf)) leaf)) (fork 41 1 (fork 61
  65 leaf (fork 63 193 (fork 101 133 (fork 12 132 leaf leaf) (fork 105 192 (fork 82 194 leaf (fork 84 194 leaf
  leaf)) leaf)) leaf)) (fork 44 1 (fork 63 193 (fork 101 192 (fork 74 194 leaf (fork 82 194 leaf leaf)) (fork
  105 161 (fork 5 33 leaf leaf) leaf)) leaf) leaf))) (fork 84 130 (fork 41 1 (fork 59 65 leaf (fork 63 193
  (fork 10 133 leaf (fork 105 192 (fork 82 134 leaf (fork 84 194 leaf leaf)) leaf)) leaf)) (fork 42 134 leaf
  leaf)) leaf)))) leaf)
set_option maxHeartbeats 1500000 in
theorem pass84_5 : blocked 8 4 4 170141183460469231731687303715884105728 :=
  checked (c := tree84_5) (by decide) (by decide +kernel)

theorem passed84 : blocked 8 4 4 314865668223527670889740462109392633856 :=
  (combine (combine (combine pass84_0 pass84_1) (combine pass84_2 pass84_3)) (combine pass84_4 pass84_5))

/- Length 8, radius 5. -/

def tree85_0 : Tree :=
  (fork 341 129 (fork 170 130 (fork 255 133 leaf leaf) (fork 174 130 (fork 251 133 leaf (fork 504 2 leaf
  leaf)) (fork 186 130 (fork 239 133 leaf leaf) (fork 190 130 (fork 235 133 leaf (fork 488 2 leaf leaf)) (fork
  234 130 (fork 191 133 leaf leaf) (fork 238 130 (fork 187 133 leaf (fork 440 134 leaf leaf)) (fork 250 130
  (fork 175 133 leaf leaf) (fork 254 1 (fork 341 130 (fork 171 133 leaf (fork 424 134 leaf leaf)) (fork 427 5
  leaf leaf)) (fork 426 130 (fork 252 134 leaf (fork 255 133 leaf leaf)) (fork 430 130 (fork 251 133 leaf
  leaf) (fork 442 130 (fork 236 134 leaf (fork 239 133 leaf leaf)) (fork 446 130 (fork 235 133 leaf leaf)
  (fork 490 130 (fork 188 1 leaf (fork 191 1 leaf leaf)) (fork 494 130 (fork 187 1 leaf leaf) (fork 506 1
  (fork 173 5 leaf (fork 175 5 leaf leaf)) (fork 510 1 (fork 171 5 leaf leaf) leaf)))))))))))))))) (fork 342
  129 (fork 169 130 (fork 252 134 (fork 451 138 leaf leaf) leaf) (fork 171 130 (fork 125 134 leaf (fork 252
  134 (fork 389 138 leaf leaf) (fork 509 2 leaf leaf))) (fork 173 130 (fork 123 134 leaf (fork 507 2 leaf
  leaf)) (fork 185 130 (fork 236 1 (fork 343 133 leaf (fork 471 131 leaf leaf)) (fork 483 2 leaf leaf)) (fork
  187 130 (fork 109 134 leaf (fork 236 134 (fork 389 1 (fork 341 133 leaf leaf) leaf) (fork 493 2 leaf leaf)))
  (fork 189 130 (fork 107 134 leaf (fork 483 2 leaf (fork 491 2 leaf leaf))) (fork 233 130 (fork 188 1 (fork
  343 133 leaf (fork 351 133 leaf leaf)) leaf) (fork 235 130 (fork 188 134 leaf (fork 445 2 leaf leaf)) (fork
  237 130 (fork 443 2 leaf leaf) (fork 249 1 (fork 343 131 (fork 419 130 (fork 172 133 leaf (fork 419 2 leaf
  leaf)) (fork 428 133 leaf leaf)) (fork 431 5 leaf leaf)) (fork 251 1 (fork 341 65 (fork 430 67 leaf leaf)
  (fork 429 5 leaf leaf)) (fork 253 1 (fork 343 65 (fork 426 97 leaf leaf) (fork 427 5 leaf leaf)) (fork 425
  131 (fork 243 1 leaf (fork 252 1 leaf (fork 255 1 leaf leaf))) (fork 427 130 (fork 125 134 leaf (fork 252 1
  leaf (fork 253 1 leaf leaf))) (fork 429 130 (fork 123 134 leaf (fork 243 1 leaf (fork 251 1 leaf leaf)))
  (fork 441 1 (fork 215 131 leaf (fork 239 5 leaf leaf)) (fork 443 1 (fork 213 131 leaf (fork 237 5 leaf
  leaf)) (fork 445 1 (fork 215 193 (fork 42 133 leaf leaf) (fork 235 5 leaf leaf)) (fork 489 1 (fork 183 65
  leaf (fork 191 5 leaf leaf)) (fork 491 1 (fork 181 65 leaf (fork 189 5 leaf leaf)) (fork 493 1 (fork 183 65
  leaf (fork 187 5 leaf leaf)) (fork 505 1 (fork 175 5 leaf leaf) (fork 507 1 (fork 173 5 leaf leaf) (fork 509
  1 (fork 171 5 leaf leaf) leaf)))))))))))))))))))))))) (fork 343 129 (fork 170 130 (fork 253 134 leaf (fork
  508 2 leaf leaf)) (fork 172 131 (fork 498 135 (fork 57 130 leaf leaf) (fork 505 133 leaf (fork 506 133 leaf
  leaf))) (fork 186 130 (fork 237 134 leaf (fork 492 2 leaf leaf)) (fork 188 1 (fork 343 65 (fork 106 97 (fork
  417 96 leaf leaf) (fork 490 97 leaf leaf)) (fork 363 65 leaf (fork 471 131 leaf (fork 491 5 leaf leaf))))
  (fork 234 130 (fork 189 133 leaf (fork 444 134 leaf leaf)) (fork 236 130 (fork 185 1 (fork 343 133 leaf
  (fork 347 193 (fork 433 161 leaf leaf) leaf)) (fork 442 134 leaf leaf)) (fork 250 130 (fork 173 133 leaf
  (fork 428 133 leaf leaf)) (fork 252 1 (fork 343 65 (fork 426 97 leaf leaf) (fork 427 5 leaf leaf)) (fork 426
  130 (fork 249 134 leaf (fork 252 134 leaf (fork 253 133 leaf leaf))) (fork 428 1 (fork 215 131 (fork 122 133
  leaf leaf) (fork 219 65 leaf (fork 247 65 leaf (fork 251 5 leaf leaf)))) (fork 442 130 (fork 233 134 leaf
  (fork 236 134 leaf (fork 237 133 leaf leaf))) (fork 444 1 (fork 215 131 (fork 106 133 leaf leaf) (fork 235 5
  leaf leaf)) (fork 490 130 (fork 185 1 leaf (fork 188 1 leaf (fork 189 1 leaf leaf))) (fork 492 1 (fork 183
  65 leaf (fork 187 5 leaf leaf)) (fork 506 1 (fork 173 5 leaf (fork 175 5 leaf leaf)) (fork 508 1 (fork 171 5
  leaf leaf) leaf)))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_0 : blocked 8 3 5 31356426390489258947804191927958219893703036961285093488599847413493086196522253235332284905802499620864 :=
  checked (c := tree85_0) (by decide) (by decide +kernel)

def tree85_1 : Tree :=
  (fork 346 129 (fork 165 130 leaf (fork 167 130 (fork 497 2 leaf leaf) (fork 173 130 (fork 119 134 leaf (fork
  503 2 leaf leaf)) (fork 175 1 (fork 341 65 leaf (fork 373 5 leaf (fork 469 5 leaf (fork 501 5 leaf leaf))))
  (fork 181 130 (fork 111 134 (fork 496 2 leaf leaf) (fork 495 2 leaf leaf)) (fork 183 130 (fork 109 1 leaf
  (fork 236 1 (fork 349 65 leaf leaf) (fork 493 1 leaf leaf))) (fork 229 130 (fork 399 2 leaf leaf) (fork 231
  1 (fork 349 193 (fork 424 133 leaf leaf) (fork 445 5 leaf leaf)) (fork 237 130 (fork 439 2 leaf leaf) (fork
  239 1 (fork 341 65 leaf (fork 437 5 leaf leaf)) (fork 245 130 (fork 399 2 leaf (fork 431 2 leaf leaf)) (fork
  247 1 (fork 349 65 leaf (fork 429 5 leaf leaf)) (fork 421 131 (fork 207 1 leaf (fork 243 1 leaf (fork 255 1
  leaf leaf))) (fork 423 1 (fork 221 65 leaf (fork 253 5 leaf leaf)) (fork 429 1 (fork 215 5 leaf (fork 219
  131 (fork 119 133 leaf leaf) (fork 247 5 leaf (fork 251 65 leaf leaf)))) (fork 431 1 (fork 213 65 leaf (fork
  245 5 leaf leaf)) (fork 437 1 (fork 219 131 (fork 111 133 leaf leaf) (fork 223 65 leaf (fork 235 5 leaf
  (fork 239 5 leaf leaf)))) (fork 439 1 (fork 221 65 leaf (fork 237 5 leaf leaf)) (fork 485 1 (fork 187 65
  leaf (fork 191 5 leaf leaf)) (fork 487 1 (fork 189 5 leaf leaf) (fork 493 1 (fork 183 5 leaf (fork 187 65
  leaf leaf)) (fork 495 1 (fork 181 5 leaf leaf) (fork 501 1 (fork 171 65 leaf (fork 175 5 leaf leaf)) (fork
  503 1 (fork 173 5 leaf leaf) leaf)))))))))))))))))))))))) (fork 347 129 (fork 166 130 leaf (fork 172 130
  (fork 118 134 (fork 389 138 leaf (fork 481 131 leaf leaf)) (fork 502 2 leaf leaf)) (fork 174 130 (fork 245
  134 leaf (fork 500 2 leaf leaf)) (fork 180 130 (fork 110 134 (fork 417 138 leaf (fork 497 6 leaf leaf))
  (fork 494 2 leaf leaf)) (fork 182 130 (fork 237 134 leaf (fork 492 2 leaf leaf)) (fork 230 130 leaf (fork
  236 130 (fork 438 134 leaf leaf) (fork 238 130 (fork 181 133 leaf (fork 436 134 leaf leaf)) (fork 244 130
  (fork 398 2 (fork 219 3 leaf leaf) (fork 430 134 leaf leaf)) (fork 246 130 (fork 173 133 leaf (fork 428 134
  leaf leaf)) (fork 422 130 (fork 237 134 leaf (fork 245 134 leaf (fork 252 1 leaf leaf))) (fork 428 1 (fork
  215 65 leaf (fork 219 131 (fork 118 133 leaf leaf) (fork 247 5 leaf (fork 251 65 leaf leaf)))) (fork 430 130
  (fork 229 134 leaf (fork 244 134 leaf (fork 245 133 leaf leaf))) (fork 436 1 (fork 219 131 (fork 110 133
  leaf leaf) (fork 223 65 leaf (fork 235 65 leaf (fork 239 5 leaf leaf)))) (fork 438 130 (fork 229 134 leaf
  (fork 236 134 leaf (fork 237 133 leaf leaf))) (fork 486 1 (fork 187 65 leaf (fork 189 5 leaf leaf)) (fork
  492 1 (fork 183 5 leaf (fork 187 65 leaf leaf)) (fork 494 1 (fork 181 5 leaf (fork 187 130 leaf leaf)) (fork
  500 1 (fork 171 65 leaf (fork 175 5 leaf leaf)) (fork 502 1 (fork 171 65 leaf (fork 173 5 leaf leaf))
  leaf)))))))))))))))))))) (fork 349 129 (fork 166 130 (fork 243 134 (fork 266 138 leaf (fork 456 6 (fork 165
  2 (fork 350 7 leaf leaf) leaf) leaf)) leaf) (fork 170 130 (fork 247 134 leaf leaf) (fork 178 130 (fork 231
  134 (fork 296 6 leaf (fork 456 6 leaf leaf)) (fork 488 2 leaf leaf)) (fork 182 130 (fork 235 133 leaf (fork
  488 2 leaf leaf)) (fork 230 130 (fork 179 1 (fork 347 131 leaf (fork 349 65 (fork 434 192 (fork 238 195 leaf
  leaf) leaf) leaf)) leaf) (fork 234 130 (fork 183 133 leaf leaf) (fork 242 130 (fork 167 134 (fork 456 6
  (fork 117 2 leaf leaf) leaf) (fork 424 2 (fork 221 3 (fork 374 1 leaf leaf) (fork 223 3 leaf leaf)) leaf))
  (fork 246 130 (fork 171 134 leaf (fork 424 2 (fork 221 134 leaf leaf) leaf)) (fork 422 130 (fork 235 134
  leaf (fork 243 1 (fork 221 131 (fork 139 3 leaf leaf) leaf) leaf)) (fork 426 130 (fork 231 134 leaf (fork
  243 134 leaf (fork 244 1 (fork 223 65 leaf leaf) (fork 247 133 leaf leaf)))) (fork 434 130 (fork 231 1 (fork
  221 131 leaf leaf) (fork 235 134 leaf leaf)) (fork 438 130 (fork 235 133 leaf leaf) (fork 486 1 (fork 187 5
  leaf (fork 189 65 leaf leaf)) (fork 490 1 (fork 181 5 leaf (fork 183 5 leaf (fork 189 130 leaf (fork 191 65
  leaf leaf)))) (fork 498 1 (fork 173 65 leaf (fork 175 5 leaf leaf)) (fork 502 130 (fork 171 1 leaf leaf)
  leaf)))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_1 : blocked 8 3 5 1576780298493174164232439365520184771797638430053193272569592327078509477310833305548137755263211409506304 :=
  checked (c := tree85_1) (by decide) (by decide +kernel)

def tree85_2 : Tree :=
  (fork 350 129 (fork 165 130 (fork 499 2 leaf leaf) (fork 169 130 (fork 244 134 (fork 391 6 leaf (fork 403 6
  leaf (fork 451 138 leaf leaf))) (fork 499 2 leaf leaf)) (fork 171 130 (fork 117 134 leaf (fork 244 134 (fork
  401 138 leaf leaf) (fork 497 2 leaf (fork 501 2 leaf leaf)))) (fork 179 130 (fork 485 2 leaf (fork 489 2
  leaf leaf)) (fork 181 130 (fork 107 134 (fork 496 2 leaf leaf) (fork 483 2 leaf (fork 491 2 leaf leaf)))
  (fork 229 130 (fork 395 2 leaf (fork 435 2 leaf leaf)) (fork 233 130 (fork 180 1 (fork 343 133 leaf (fork
  351 133 leaf leaf)) (fork 435 2 leaf leaf)) (fork 235 130 (fork 180 134 leaf (fork 433 2 leaf (fork 437 2
  leaf leaf))) (fork 243 1 (fork 349 130 (fork 421 2 leaf (fork 425 2 leaf leaf)) (fork 429 5 leaf leaf))
  (fork 245 130 (fork 395 2 leaf (fork 419 2 leaf (fork 427 2 leaf leaf))) (fork 421 130 (fork 203 1 leaf
  (fork 243 1 leaf (fork 251 1 leaf leaf))) (fork 425 130 (fork 243 1 leaf (fork 244 1 (fork 223 133 leaf
  leaf) (fork 247 1 leaf leaf))) (fork 427 130 (fork 117 134 leaf (fork 244 1 leaf (fork 245 1 leaf leaf)))
  (fork 435 1 (fork 221 130 leaf (fork 237 5 leaf leaf)) (fork 437 130 (fork 107 134 leaf (fork 203 1 leaf
  (fork 235 1 leaf leaf))) (fork 485 1 (fork 187 5 leaf (fork 191 65 leaf leaf)) (fork 489 1 (fork 183 5 leaf
  (fork 191 65 leaf leaf)) (fork 491 1 (fork 181 5 leaf (fork 189 65 leaf leaf)) (fork 499 1 (fork 173 5 leaf
  leaf) (fork 501 130 (fork 171 1 leaf leaf) leaf)))))))))))))))))))) (fork 351 129 (fork 170 130 (fork 245
  134 leaf (fork 500 2 leaf leaf)) (fork 178 130 (fork 229 134 (fork 296 6 leaf (fork 396 6 (fork 123 1 leaf
  leaf) (fork 456 136 (fork 229 137 leaf leaf) leaf))) (fork 233 134 (fork 292 6 leaf (fork 396 6 (fork 119 2
  leaf leaf) (fork 452 136 (fork 233 137 leaf leaf) leaf))) (fork 484 2 leaf (fork 488 2 leaf leaf)))) (fork
  180 131 (fork 458 135 (fork 225 143 leaf leaf) (fork 482 1 (fork 347 3 (fork 181 67 leaf leaf) (fork 351 3
  (fork 181 67 leaf leaf) leaf)) (fork 489 133 leaf (fork 490 133 leaf leaf)))) (fork 234 130 (fork 181 133
  leaf (fork 436 133 leaf leaf)) (fork 242 1 (fork 349 65 (fork 422 97 (fork 137 96 leaf leaf) leaf) (fork 351
  65 leaf (fork 429 5 leaf (fork 431 65 leaf leaf)))) (fork 244 1 (fork 347 131 (fork 418 3 (fork 245 67 leaf
  leaf) (fork 425 133 leaf leaf)) (fork 351 65 (fork 426 97 leaf leaf) (fork 427 5 leaf (fork 431 65 leaf
  leaf)))) (fork 426 130 (fork 229 134 leaf (fork 244 134 leaf (fork 245 133 leaf leaf))) (fork 434 130 (fork
  229 1 (fork 223 131 leaf leaf) (fork 233 1 (fork 223 131 leaf leaf) (fork 236 1 leaf leaf))) (fork 436 1
  (fork 219 65 leaf (fork 223 131 (fork 106 133 leaf leaf) (fork 235 5 leaf (fork 239 65 leaf leaf)))) (fork
  490 130 (fork 165 1 leaf (fork 180 1 leaf (fork 181 1 leaf leaf))) (fork 498 1 (fork 173 5 leaf (fork 175 65
  leaf leaf)) (fork 500 1 (fork 171 5 leaf (fork 175 65 leaf leaf)) leaf)))))))))))) (fork 362 129 (fork 149
  130 leaf (fork 151 130 leaf (fork 157 130 (fork 455 2 leaf leaf) (fork 159 130 (fork 453 1 leaf leaf) (fork
  181 130 (fork 95 134 (fork 452 2 (fork 426 6 leaf leaf) leaf) (fork 479 2 leaf leaf)) (fork 183 130 (fork 93
  1 leaf (fork 220 134 leaf (fork 477 1 leaf leaf))) (fork 189 130 (fork 87 134 leaf (fork 455 2 leaf (fork
  471 2 leaf leaf))) (fork 191 1 (fork 341 5 leaf (fork 469 5 leaf leaf)) (fork 213 130 (fork 447 2 leaf leaf)
  (fork 215 130 (fork 188 134 leaf (fork 445 1 leaf leaf)) (fork 221 130 (fork 439 2 leaf leaf) (fork 223 1
  (fork 373 65 leaf (fork 437 5 leaf leaf)) (fork 405 130 (fork 207 1 leaf (fork 255 1 leaf leaf)) (fork 407 1
  (fork 237 65 leaf (fork 253 5 leaf leaf)) (fork 413 130 (fork 247 1 leaf leaf) (fork 415 1 (fork 245 5 leaf
  leaf) (fork 437 1 (fork 219 5 leaf (fork 223 5 leaf (fork 235 193 (fork 92 133 leaf leaf) (fork 239 65 leaf
  leaf)))) (fork 439 1 (fork 221 5 leaf (fork 237 65 leaf leaf)) (fork 445 1 (fork 215 5 leaf (fork 235 193
  (fork 84 161 leaf leaf) leaf)) (fork 447 1 (fork 213 5 leaf leaf) (fork 469 130 (fork 188 1 leaf (fork 191 1
  leaf leaf)) (fork 471 1 (fork 173 5 leaf (fork 189 5 leaf leaf)) (fork 477 1 (fork 171 130 leaf (fork 183 5
  leaf leaf)) (fork 479 1 (fork 181 5 leaf leaf) leaf)))))))))))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_2 : blocked 8 3 5 9401050826943303126092754849843254370325119890600784326200376652646996869086699228279006049198405189187403776 :=
  checked (c := tree85_2) (by decide) (by decide +kernel)

def tree85_3 : Tree :=
  (fork 363 129 (fork 150 130 leaf (fork 158 130 leaf (fork 180 130 (fork 94 134 (fork 401 142 leaf (fork 453
  138 leaf leaf)) (fork 478 2 leaf leaf)) (fork 182 130 (fork 221 134 leaf (fork 476 2 leaf leaf)) (fork 188
  130 (fork 86 134 (fork 389 142 leaf leaf) (fork 454 2 leaf (fork 470 2 leaf leaf))) (fork 190 130 (fork 213
  134 leaf (fork 468 2 leaf leaf)) (fork 212 130 (fork 446 134 leaf leaf) (fork 214 130 (fork 189 133 leaf
  (fork 444 134 leaf leaf)) (fork 220 130 (fork 438 133 leaf leaf) (fork 222 130 (fork 181 133 leaf (fork 436
  133 leaf leaf)) (fork 406 130 (fork 189 134 leaf (fork 221 134 leaf (fork 252 1 leaf leaf))) (fork 414 1
  (fork 235 130 (fork 181 133 leaf (fork 213 134 leaf leaf)) (fork 245 5 leaf leaf)) (fork 436 1 (fork 219 65
  leaf (fork 223 5 leaf (fork 235 131 (fork 94 133 leaf leaf) (fork 239 65 leaf leaf)))) (fork 438 130 (fork
  157 134 leaf (fork 220 134 leaf (fork 221 133 leaf leaf))) (fork 444 1 (fork 215 5 leaf (fork 235 131 (fork
  86 133 leaf leaf) leaf)) (fork 446 1 (fork 213 5 leaf (fork 235 131 (fork 84 133 leaf (fork 149 3 leaf
  leaf)) leaf)) (fork 468 130 (fork 189 1 leaf (fork 190 1 leaf leaf)) (fork 470 130 (fork 157 134 leaf (fork
  188 1 leaf (fork 189 1 leaf leaf))) (fork 476 1 (fork 171 130 leaf (fork 183 5 leaf leaf)) (fork 478 1 (fork
  171 65 leaf (fork 181 5 leaf leaf)) leaf)))))))))))))))))))) (fork 365 129 (fork 150 130 leaf (fork 154 130
  leaf (fork 178 130 (fork 472 2 leaf leaf) (fork 182 130 (fork 219 133 leaf (fork 472 2 leaf leaf)) (fork 186
  130 (fork 215 133 leaf leaf) (fork 210 130 (fork 440 134 leaf leaf) (fork 214 130 (fork 187 133 leaf (fork
  440 134 leaf leaf)) (fork 218 130 (fork 183 133 leaf leaf) (fork 406 130 (fork 187 1 (fork 237 133 leaf
  leaf) (fork 219 134 leaf leaf)) (fork 410 130 (fork 183 1 (fork 237 133 leaf leaf) (fork 215 134 leaf leaf))
  (fork 434 130 (fork 215 134 leaf (fork 219 134 leaf leaf)) (fork 438 130 (fork 155 1 (fork 237 133 leaf
  leaf) (fork 211 134 leaf (fork 219 133 leaf leaf))) (fork 442 1 (fork 213 5 leaf (fork 215 5 leaf (fork 237
  131 (fork 151 3 leaf leaf) (fork 239 65 leaf leaf)))) (fork 466 130 (fork 183 1 leaf (fork 187 1 leaf leaf))
  (fork 470 130 (fork 155 134 leaf (fork 179 1 leaf (fork 187 1 leaf leaf))) (fork 474 1 (fork 173 193 (fork
  311 133 leaf leaf) (fork 175 65 leaf (fork 181 5 leaf (fork 183 5 leaf leaf)))) leaf)))))))))))))))) (fork
  366 129 (fork 149 130 leaf (fork 155 130 (fork 453 2 leaf leaf) (fork 179 130 (fork 453 2 leaf (fork 473 2
  leaf leaf)) (fork 181 130 (fork 91 134 (fork 452 2 (fork 430 6 leaf leaf) leaf) (fork 475 2 leaf leaf))
  (fork 185 130 (fork 212 134 (fork 391 6 (fork 125 1 leaf leaf) leaf) (fork 467 2 leaf leaf)) (fork 187 1
  (fork 341 5 leaf (fork 365 193 (fork 466 133 leaf leaf) (fork 469 5 leaf (fork 493 65 leaf leaf)))) (fork
  211 130 (fork 441 2 leaf leaf) (fork 213 130 (fork 443 2 leaf leaf) (fork 217 130 (fork 180 1 (fork 367 133
  leaf (fork 431 65 leaf leaf)) (fork 435 2 leaf leaf)) (fork 219 130 (fork 180 1 (fork 365 133 leaf leaf)
  (fork 433 2 leaf (fork 437 2 leaf leaf))) (fork 405 130 (fork 203 1 leaf (fork 251 1 leaf leaf)) (fork 411 1
  (fork 237 65 leaf (fork 245 5 leaf leaf)) (fork 435 1 (fork 221 5 leaf (fork 237 130 leaf leaf)) (fork 437
  130 (fork 91 134 leaf (fork 203 1 leaf (fork 219 1 leaf leaf))) (fork 441 1 (fork 215 5 leaf (fork 239 193
  (fork 84 133 leaf leaf) leaf)) (fork 443 1 (fork 213 5 leaf (fork 237 131 leaf leaf)) (fork 467 1 (fork 173
  65 leaf (fork 189 5 leaf leaf)) (fork 469 130 (fork 187 1 leaf leaf) (fork 473 1 (fork 175 65 leaf (fork 183
  5 leaf leaf)) (fork 475 1 (fork 173 65 leaf (fork 181 5 leaf leaf)) leaf)))))))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_3 : blocked 8 3 5 244248428608478655700505982066091050847070985086465266553558261039349738611919278120224695832015945115321237504 :=
  checked (c := tree85_3) (by decide) (by decide +kernel)

def tree85_4 : Tree :=
  (fork 367 129 (fork 154 130 leaf (fork 178 130 (fork 217 134 (fork 276 6 leaf leaf) (fork 472 2 leaf leaf))
  (fork 180 130 (fork 90 134 (fork 401 6 leaf (fork 453 138 leaf leaf)) (fork 217 134 (fork 274 138 leaf (fork
  394 6 (fork 117 142 leaf leaf) leaf)) (fork 474 2 leaf leaf))) (fork 186 130 (fork 213 133 leaf (fork 468 2
  leaf leaf)) (fork 210 130 (fork 185 134 (fork 390 6 (fork 211 2 leaf leaf) leaf) (fork 440 134 leaf leaf))
  (fork 212 130 (fork 185 134 (fork 390 138 leaf leaf) (fork 442 134 leaf leaf)) (fork 218 130 (fork 181 134
  leaf (fork 436 134 leaf leaf)) (fork 410 130 (fork 181 134 leaf (fork 213 134 leaf (fork 244 1 leaf leaf)))
  (fork 434 130 (fork 213 134 leaf (fork 217 1 (fork 239 131 (fork 153 3 leaf leaf) leaf) (fork 220 1 leaf
  leaf))) (fork 436 1 (fork 219 5 leaf (fork 223 65 leaf (fork 235 65 leaf (fork 239 193 (fork 89 133 leaf
  (fork 90 161 leaf leaf)) leaf)))) (fork 442 130 (fork 149 134 leaf (fork 212 134 leaf (fork 213 133 leaf
  leaf))) (fork 466 130 (fork 181 1 leaf (fork 185 1 leaf (fork 188 1 leaf leaf))) (fork 468 130 (fork 185 1
  leaf (fork 186 1 leaf leaf)) (fork 474 130 (fork 149 134 leaf (fork 180 1 leaf (fork 181 1 leaf leaf)))
  leaf)))))))))))))) (fork 373 129 (fork 154 130 (fork 207 134 (fork 296 6 leaf leaf) leaf) (fork 158 130
  (fork 203 134 (fork 290 138 leaf leaf) leaf) (fork 170 130 (fork 223 134 leaf leaf) (fork 174 130 (fork 219
  134 leaf (fork 472 2 leaf leaf)) (fork 202 130 (fork 159 134 leaf leaf) (fork 206 130 (fork 155 1 (fork 373
  65 (fork 410 192 (fork 238 195 leaf leaf) leaf) (fork 437 65 leaf leaf)) leaf) (fork 218 130 (fork 175 134
  leaf leaf) (fork 222 130 (fork 171 134 leaf (fork 424 2 (fork 245 134 leaf leaf) leaf)) (fork 410 130 (fork
  175 134 leaf (fork 207 1 (fork 245 134 (fork 296 6 leaf leaf) leaf) leaf)) (fork 414 1 (fork 235 5 leaf
  (fork 245 130 (fork 171 133 leaf (fork 203 134 (fork 290 6 leaf leaf) leaf)) leaf)) (fork 426 131 (fork 159
  135 leaf (fork 207 1 leaf (fork 220 1 leaf (fork 223 1 leaf leaf)))) (fork 430 130 (fork 155 134 (fork 464
  142 leaf leaf) (fork 203 134 leaf (fork 219 133 leaf leaf))) (fork 458 130 (fork 159 134 leaf (fork 175 1
  leaf leaf)) (fork 462 1 (fork 181 131 (fork 43 133 leaf leaf) (fork 187 5 leaf leaf)) (fork 474 130 (fork
  172 1 leaf (fork 175 1 leaf leaf)) (fork 478 130 (fork 171 1 leaf leaf) leaf)))))))))))))))) (fork 374 129
  (fork 155 130 (fork 461 2 leaf leaf) (fork 157 130 (fork 459 2 leaf leaf) (fork 169 130 (fork 220 134 (fork
  403 6 leaf (fork 483 6 leaf leaf)) leaf) (fork 171 130 (fork 93 1 (fork 501 65 leaf leaf) (fork 220 133 leaf
  (fork 477 2 leaf leaf))) (fork 173 130 (fork 91 134 leaf (fork 475 2 leaf leaf)) (fork 203 130 (fork 413 2
  leaf leaf) (fork 205 130 (fork 411 2 leaf (fork 419 2 leaf leaf)) (fork 217 130 (fork 172 1 (fork 375 133
  leaf (fork 439 65 leaf leaf)) (fork 419 2 leaf leaf)) (fork 219 130 (fork 172 1 (fork 373 133 leaf leaf)
  (fork 397 2 leaf (fork 429 2 leaf leaf))) (fork 221 130 (fork 395 2 leaf (fork 419 2 leaf (fork 427 2 leaf
  leaf))) (fork 411 1 (fork 237 5 leaf (fork 245 65 leaf leaf)) (fork 413 1 (fork 235 5 leaf (fork 247 130
  leaf leaf)) (fork 425 130 (fork 211 1 leaf (fork 220 134 leaf (fork 223 1 leaf leaf))) (fork 427 130 (fork
  93 134 leaf (fork 220 1 leaf (fork 221 1 leaf leaf))) (fork 429 130 (fork 91 134 leaf (fork 211 1 leaf (fork
  219 1 leaf leaf))) (fork 459 1 (fork 181 65 leaf (fork 189 5 leaf leaf)) (fork 461 1 (fork 183 130 leaf
  (fork 187 5 leaf leaf)) (fork 473 1 (fork 175 5 leaf (fork 183 65 leaf leaf)) (fork 475 1 (fork 173 5 leaf
  (fork 181 65 leaf leaf)) (fork 477 130 (fork 171 1 leaf leaf) leaf)))))))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_4 : blocked 8 3 5 58018395964844776061781728663083781924288861688231134085952916160731691756431286987327220056097326039700921647104 :=
  checked (c := tree85_4) (by decide) (by decide +kernel)

def tree85_5 : Tree :=
  (fork 375 129 (fork 154 130 (fork 205 134 (fork 296 6 leaf (fork 420 6 (fork 91 142 leaf leaf) leaf)) (fork
  460 2 (fork 183 134 leaf leaf) leaf)) (fork 170 130 (fork 221 133 leaf (fork 476 2 leaf leaf)) (fork 172 130
  (fork 90 134 (fork 393 6 leaf leaf) (fork 217 134 (fork 266 142 leaf (fork 402 142 leaf (fork 482 6 leaf
  leaf))) (fork 474 2 leaf leaf))) (fork 202 130 (fork 157 134 leaf (fork 412 2 (fork 247 3 leaf leaf) leaf))
  (fork 218 130 (fork 173 134 leaf (fork 428 134 leaf leaf)) (fork 220 1 (fork 363 65 leaf (fork 375 65 (fork
  426 97 leaf leaf) (fork 427 5 leaf (fork 439 193 leaf leaf)))) (fork 410 130 (fork 173 1 (fork 247 133 leaf
  leaf) (fork 205 133 leaf (fork 236 1 leaf leaf))) (fork 426 130 (fork 157 1 (fork 215 65 leaf (fork 247 133
  leaf leaf)) (fork 205 133 leaf (fork 217 133 leaf (fork 220 134 leaf (fork 221 133 leaf leaf))))) (fork 428
  1 (fork 215 65 leaf (fork 219 5 leaf (fork 247 193 (fork 89 133 leaf (fork 90 161 leaf leaf)) (fork 251 65
  leaf leaf)))) (fork 458 130 (fork 157 134 leaf (fork 173 1 leaf (fork 188 1 leaf leaf))) (fork 474 130 (fork
  169 1 leaf (fork 172 1 leaf (fork 173 1 leaf leaf))) (fork 476 1 (fork 171 5 leaf (fork 183 130 leaf leaf))
  leaf)))))))))))) (fork 378 129 (fork 149 130 (fork 463 2 leaf leaf) (fork 151 130 (fork 461 1 leaf leaf)
  (fork 165 130 (fork 463 2 leaf leaf) (fork 167 130 (fork 461 1 leaf (fork 465 2 leaf leaf)) (fork 173 130
  (fork 87 134 leaf (fork 455 2 leaf (fork 471 2 leaf leaf))) (fork 175 1 (fork 341 5 leaf (fork 373 65 leaf
  (fork 469 5 leaf (fork 501 5 leaf leaf)))) (fork 205 130 (fork 407 2 leaf (fork 423 2 leaf leaf)) (fork 207
  1 (fork 373 65 leaf (fork 437 5 leaf leaf)) (fork 213 130 (fork 399 2 leaf (fork 431 2 leaf leaf)) (fork 215
  130 (fork 172 1 (fork 381 65 leaf leaf) (fork 397 1 leaf (fork 429 1 leaf leaf))) (fork 405 130 (fork 207 1
  leaf (fork 239 1 leaf leaf)) (fork 407 1 (fork 237 5 leaf (fork 253 65 leaf leaf)) (fork 421 130 (fork 207 1
  leaf (fork 211 1 leaf (fork 223 1 leaf leaf))) (fork 423 1 (fork 221 5 leaf (fork 253 65 leaf leaf)) (fork
  429 1 (fork 215 5 leaf (fork 219 65 leaf (fork 247 5 leaf (fork 251 193 (fork 84 161 leaf leaf) leaf))))
  (fork 431 1 (fork 213 5 leaf (fork 245 65 leaf leaf)) (fork 461 1 (fork 183 5 leaf (fork 187 130 leaf leaf))
  (fork 463 1 (fork 181 5 leaf leaf) (fork 469 130 (fork 172 1 leaf (fork 175 1 leaf leaf)) (fork 471 1 (fork
  173 5 leaf (fork 189 5 leaf leaf)) leaf)))))))))))))))))))) (fork 379 129 (fork 150 130 (fork 205 134 (fork
  292 6 leaf (fork 424 6 (fork 87 142 leaf leaf) leaf)) (fork 460 2 (fork 187 134 leaf leaf) leaf)) (fork 166
  130 (fork 205 134 (fork 276 6 leaf leaf) (fork 460 2 leaf leaf)) (fork 172 130 (fork 86 134 (fork 389 142
  (fork 304 138 (fork 233 2 leaf leaf) leaf) leaf) (fork 454 2 leaf (fork 470 2 leaf leaf))) (fork 174 130
  (fork 213 134 leaf (fork 468 2 leaf leaf)) (fork 206 1 (fork 373 65 leaf (fork 379 65 leaf (fork 437 5 leaf
  (fork 443 131 leaf leaf)))) (fork 212 130 (fork 398 2 (fork 251 3 leaf leaf) (fork 430 134 leaf leaf)) (fork
  214 130 (fork 173 133 leaf (fork 428 134 leaf leaf)) (fork 406 130 (fork 173 1 (fork 251 133 leaf leaf)
  (fork 205 1 (fork 251 133 leaf leaf) (fork 236 1 leaf leaf))) (fork 422 130 (fork 205 1 (fork 251 133 leaf
  leaf) (fork 213 134 leaf (fork 220 1 leaf leaf))) (fork 428 1 (fork 215 5 leaf (fork 219 65 leaf (fork 247
  65 leaf (fork 251 131 (fork 86 133 leaf leaf) leaf)))) (fork 430 130 (fork 149 134 leaf (fork 212 134 leaf
  (fork 213 133 leaf leaf))) (fork 462 1 (fork 181 5 leaf (fork 187 131 leaf leaf)) (fork 468 130 (fork 173 1
  leaf (fork 174 1 leaf leaf)) (fork 470 130 (fork 165 1 leaf (fork 172 1 leaf (fork 173 1 leaf leaf)))
  leaf)))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_5 : blocked 8 3 5 1923926083808324180287062504889824892826159144065695638083412763879185633373887236885462219476802521523761132339200 :=
  checked (c := tree85_5) (by decide) (by decide +kernel)

def tree85_6 : Tree :=
  (fork 381 129 (fork 150 130 (fork 203 134 (fork 290 138 leaf leaf) leaf) (fork 166 130 (fork 203 134 (fork
  274 142 leaf (fork 408 6 (fork 119 2 leaf leaf) leaf)) (fork 211 134 (fork 266 138 leaf (fork 408 6 (fork
  111 1 leaf leaf) (fork 488 138 leaf leaf))) leaf)) (fork 170 130 (fork 215 134 leaf leaf) (fork 202 130
  (fork 151 134 leaf (fork 167 134 (fork 408 6 (fork 205 2 leaf leaf) leaf) leaf)) (fork 210 130 (fork 167 134
  (fork 408 6 (fork 205 2 leaf leaf) (fork 488 138 leaf leaf)) (fork 424 2 (fork 253 3 (fork 342 1 leaf leaf)
  (fork 255 3 leaf leaf)) leaf)) (fork 214 130 (fork 171 134 leaf (fork 424 2 (fork 253 134 leaf leaf) leaf))
  (fork 406 130 (fork 171 134 leaf (fork 203 1 (fork 253 134 (fork 290 6 leaf leaf) leaf) leaf)) (fork 422 130
  (fork 203 1 (fork 253 134 (fork 274 6 leaf leaf) leaf) (fork 211 1 (fork 253 134 (fork 266 6 leaf leaf)
  leaf) leaf)) (fork 426 130 (fork 151 134 (fork 452 138 leaf leaf) (fork 211 133 leaf (fork 212 1 (fork 255
  65 leaf leaf) (fork 215 133 leaf leaf)))) (fork 458 130 (fork 151 134 leaf (fork 167 1 leaf leaf)) (fork 466
  130 (fork 167 1 leaf (fork 171 1 leaf leaf)) (fork 470 130 (fork 171 1 leaf leaf) leaf)))))))))))) (fork 382
  129 (fork 149 130 (fork 459 2 leaf leaf) (fork 165 130 (fork 459 2 leaf (fork 467 2 leaf leaf)) (fork 169
  130 (fork 212 134 (fork 391 6 (fork 109 1 leaf leaf) (fork 483 6 (fork 185 2 leaf leaf) leaf)) (fork 467 2
  leaf leaf)) (fork 171 130 (fork 85 1 (fork 509 65 leaf leaf) (fork 212 134 (fork 481 138 leaf leaf) (fork
  453 2 leaf (fork 465 2 leaf (fork 469 2 leaf leaf))))) (fork 203 130 (fork 405 2 leaf (fork 421 2 leaf
  leaf)) (fork 211 130 (fork 421 2 leaf (fork 425 2 leaf leaf)) (fork 213 130 (fork 395 2 leaf (fork 419 2
  leaf (fork 427 2 leaf leaf))) (fork 405 130 (fork 203 1 leaf (fork 235 1 leaf leaf)) (fork 421 130 (fork 203
  1 leaf (fork 211 1 leaf (fork 219 1 leaf leaf))) (fork 425 130 (fork 211 1 leaf (fork 212 134 leaf (fork 215
  1 leaf leaf))) (fork 427 130 (fork 85 134 leaf (fork 212 1 leaf (fork 213 1 leaf leaf))) (fork 459 1 (fork
  181 5 leaf (fork 189 65 leaf leaf)) (fork 467 1 (fork 173 5 leaf (fork 189 65 leaf leaf)) (fork 469 130
  (fork 171 1 leaf leaf) leaf)))))))))))))) (fork 383 129 (fork 170 130 (fork 213 134 leaf (fork 468 2 leaf
  leaf)) (fork 202 130 (fork 149 134 leaf (fork 165 134 (fork 408 131 (fork 421 133 leaf leaf) leaf) (fork 404
  2 (fork 255 3 leaf leaf) (fork 420 2 (fork 255 3 leaf leaf) leaf)))) (fork 210 130 (fork 165 134 (fork 408
  131 (fork 421 133 leaf leaf) (fork 488 6 (fork 87 2 leaf leaf) leaf)) (fork 169 134 (fork 390 131 (fork 425
  133 leaf leaf) (fork 484 6 (fork 91 1 leaf leaf) leaf)) (fork 420 2 (fork 255 3 leaf leaf) (fork 424 2 (fork
  253 3 leaf (fork 255 3 leaf leaf)) leaf)))) (fork 212 130 (fork 169 134 (fork 390 132 (fork 169 133 leaf
  leaf) (fork 482 136 (fork 169 137 leaf leaf) leaf)) (fork 394 2 (fork 255 3 leaf leaf) (fork 418 2 (fork 255
  3 leaf leaf) (fork 426 134 leaf leaf)))) (fork 426 130 (fork 149 134 leaf (fork 212 134 leaf (fork 213 133
  leaf leaf))) (fork 458 130 (fork 149 134 leaf (fork 165 1 leaf (fork 180 1 leaf leaf))) (fork 466 130 (fork
  165 1 leaf (fork 169 1 leaf (fork 172 1 leaf leaf))) (fork 468 130 (fork 169 1 leaf (fork 170 1 leaf leaf))
  leaf)))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_6 : blocked 8 3 5 34476755421845169310744160087625662079444771861657265834454756728715006550060059284987482973024301185705799491518464 :=
  checked (c := tree85_6) (by decide) (by decide +kernel)

def tree85_7 : Tree :=
  (fork 426 192 (fork 213 193 (fork 126 194 leaf (fork 376 194 (fork 271 130 leaf leaf) (fork 382 194 leaf
  leaf))) (fork 215 193 (fork 124 194 leaf (fork 316 195 (fork 105 1 leaf leaf) (fork 376 194 (fork 269 130
  leaf leaf) (fork 380 194 leaf leaf)))) (fork 221 193 (fork 118 194 leaf (fork 374 194 leaf leaf)) (fork 223
  193 (fork 116 194 leaf (fork 308 195 (fork 105 1 leaf leaf) (fork 356 195 (fork 433 64 leaf leaf) (fork 372
  194 leaf leaf)))) (fork 245 193 (fork 94 194 leaf (fork 286 195 (fork 75 1 leaf leaf) (fork 344 194 (fork
  271 130 leaf leaf) (fork 350 194 leaf leaf)))) (fork 247 193 (fork 92 194 leaf (fork 332 195 (fork 409 64
  leaf leaf) (fork 344 194 (fork 269 130 leaf leaf) (fork 348 194 leaf leaf)))) (fork 253 193 (fork 86 194
  leaf (fork 278 195 (fork 75 64 leaf leaf) (fork 326 195 (fork 403 64 (fork 299 194 leaf leaf) leaf) (fork
  342 194 leaf leaf)))) (fork 255 193 (fork 84 194 leaf (fork 340 194 leaf leaf)) (fork 341 193 (fork 248 64
  (fork 175 65 leaf leaf) (fork 254 194 leaf leaf)) (fork 343 193 (fork 248 64 (fork 173 65 leaf leaf) (fork
  252 64 leaf (fork 508 64 leaf leaf))) (fork 349 193 (fork 246 194 leaf leaf) (fork 351 64 (fork 181 65 leaf
  (fork 245 65 leaf leaf)) (fork 373 193 (fork 216 64 (fork 175 65 leaf leaf) (fork 222 194 leaf leaf)) (fork
  375 64 (fork 173 65 leaf (fork 221 65 leaf leaf)) (fork 381 64 (fork 171 193 (fork 198 194 leaf (fork 214
  194 leaf leaf)) (fork 215 65 leaf leaf)) (fork 383 64 (fork 213 65 leaf leaf) leaf)))))))))))))))) (fork 427
  192 (fork 213 160 (fork 126 161 leaf (fork 286 32 (fork 171 161 (fork 113 129 leaf leaf) leaf) (fork 326 161
  (fork 61 129 leaf leaf) (fork 350 161 leaf (fork 374 161 leaf (fork 380 161 leaf (fork 382 161 leaf
  leaf))))))) (fork 214 160 (fork 125 161 leaf (fork 380 32 (fork 171 161 leaf leaf) leaf)) (fork 221 160
  (fork 118 161 leaf (fork 278 32 (fork 171 161 (fork 121 96 leaf leaf) leaf) (fork 326 32 (fork 171 161 (fork
  497 33 leaf leaf) leaf) (fork 342 161 leaf (fork 372 161 leaf (fork 374 161 leaf (fork 382 161 leaf
  leaf))))))) (fork 222 160 (fork 117 161 leaf (fork 372 161 leaf leaf)) (fork 245 160 (fork 94 161 leaf (fork
  158 161 (fork 353 129 (fork 244 162 leaf leaf) leaf) (fork 278 32 (fork 171 161 (fork 77 33 leaf leaf) leaf)
  (fork 286 161 leaf (fork 326 32 (fork 171 161 (fork 29 33 leaf leaf) leaf) (fork 342 161 leaf (fork 348 161
  leaf (fork 350 161 leaf (fork 382 161 leaf leaf))))))))) (fork 246 160 (fork 93 161 leaf (fork 348 32 (fork
  171 161 leaf leaf) leaf)) (fork 253 193 (fork 82 129 leaf (fork 86 129 leaf (fork 278 194 leaf (fork 294 1
  (fork 475 129 leaf leaf) (fork 326 194 leaf (fork 338 194 leaf (fork 342 194 leaf (fork 406 129 (fork 252 1
  leaf leaf) leaf)))))))) (fork 254 160 (fork 85 161 (fork 312 129 leaf leaf) (fork 340 32 (fork 171 161 leaf
  leaf) leaf)) (fork 340 193 (fork 249 64 (fork 175 194 leaf leaf) (fork 255 64 leaf leaf)) (fork 342 193
  (fork 61 195 (fork 232 64 leaf leaf) (fork 249 64 leaf (fork 253 194 leaf (fork 509 194 leaf leaf)))) (fork
  348 193 (fork 241 64 (fork 171 194 leaf leaf) (fork 247 64 leaf (fork 497 64 (fork 171 194 leaf leaf)
  leaf))) (fork 350 64 (fork 171 65 (fork 500 67 leaf leaf) (fork 181 65 leaf (fork 235 65 leaf (fork 245 65
  leaf leaf)))) (fork 372 193 (fork 217 64 (fork 175 194 leaf leaf) (fork 223 64 leaf leaf)) (fork 374 64
  (fork 171 65 (fork 476 67 leaf leaf) (fork 173 65 leaf (fork 219 65 leaf (fork 221 65 leaf leaf)))) (fork
  380 64 (fork 171 193 (fork 209 194 leaf (fork 465 194 leaf leaf)) (fork 215 65 leaf leaf)) (fork 382 64
  (fork 171 65 (fork 468 67 leaf leaf) (fork 213 65 leaf leaf)) leaf)))))))))))))))) (fork 429 129 (fork 86
  130 (fork 243 134 (fork 266 138 leaf (fork 312 131 leaf leaf)) (fork 251 133 leaf leaf)) (fork 90 131 (fork
  247 133 leaf (fork 279 1 (fork 429 3 (fork 250 5 leaf leaf) (fork 493 133 leaf leaf)) (fork 375 133 leaf
  leaf))) (fork 118 130 (fork 211 1 (fork 427 131 leaf (fork 429 65 (fork 219 97 leaf leaf) leaf)) (fork 219
  134 leaf leaf)) (fork 122 130 (fork 211 134 (fork 324 138 leaf leaf) (fork 212 134 (fork 323 131 leaf leaf)
  (fork 215 133 leaf leaf))) (fork 210 130 (fork 119 134 (fork 312 6 leaf (fork 328 6 leaf leaf)) (fork 123
  134 (fork 324 142 leaf leaf) (fork 376 2 (fork 173 3 (fork 470 1 leaf leaf) (fork 175 3 leaf leaf)) leaf)))
  (fork 214 130 (fork 123 133 leaf (fork 376 134 (fork 227 2 leaf leaf) leaf)) (fork 218 130 (fork 119 133
  leaf leaf) (fork 242 130 (fork 87 134 (fork 312 138 leaf leaf) (fork 91 134 (fork 276 142 leaf leaf) (fork
  344 2 (fork 173 3 (fork 502 1 leaf leaf) (fork 175 3 leaf leaf)) leaf))) (fork 246 130 (fork 91 134 leaf
  (fork 344 134 (fork 147 2 leaf leaf) leaf)) (fork 250 130 (fork 87 133 leaf leaf) (fork 338 130 (fork 247
  134 (fork 312 6 leaf leaf) (fork 251 133 leaf leaf)) (fork 342 130 (fork 123 134 leaf (fork 243 134 (fork
  312 6 (fork 85 1 leaf leaf) leaf) (fork 251 133 leaf leaf))) (fork 346 130 (fork 119 134 leaf (fork 243 134
  leaf (fork 244 134 leaf (fork 247 133 leaf leaf)))) (fork 370 130 (fork 215 134 leaf (fork 219 133 leaf
  leaf)) (fork 374 130 (fork 91 134 leaf (fork 211 134 leaf (fork 219 133 leaf leaf))) (fork 378 1 (fork 173
  193 (fork 87 133 leaf (fork 455 225 leaf (fork 471 97 leaf leaf))) (fork 175 193 leaf (fork 213 5 leaf (fork
  215 5 leaf leaf)))) leaf)))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_7 : blocked 8 3 5 1906210414708060215960159751598370046112550489320873895429704711672552149116367615839982404196595959941956457535964955632419733504 :=
  checked (c := tree85_7) (by decide) (by decide +kernel)

def tree85_8 : Tree :=
  (fork 430 192 (fork 213 193 (fork 122 194 (fork 291 64 leaf leaf) (fork 376 195 (fork 43 64 leaf leaf) (fork
  378 194 leaf leaf))) (fork 215 160 (fork 125 129 (fork 211 161 leaf (fork 219 161 leaf (fork 339 130 leaf
  leaf))) (fork 369 32 leaf (fork 377 32 leaf (fork 379 32 (fork 173 96 (fork 468 64 leaf leaf) leaf) leaf))))
  (fork 219 193 (fork 116 195 (fork 269 64 (fork 430 194 leaf leaf) leaf) (fork 308 194 (fork 353 224 leaf
  leaf) (fork 356 194 (fork 305 130 leaf leaf) (fork 372 194 leaf leaf)))) (fork 221 193 (fork 114 194 (fork
  267 130 leaf leaf) (fork 370 194 leaf leaf)) (fork 245 193 (fork 90 194 (fork 291 64 leaf leaf) (fork 282
  194 leaf (fork 344 195 (fork 43 64 leaf leaf) (fork 346 194 leaf leaf)))) (fork 247 193 (fork 90 194 (fork
  269 64 leaf leaf) (fork 92 194 leaf (fork 282 194 (fork 333 64 leaf leaf) (fork 344 195 leaf (fork 346 195
  (fork 41 64 leaf leaf) (fork 348 194 leaf leaf)))))) (fork 251 193 (fork 84 195 (fork 269 64 (fork 430 194
  leaf leaf) leaf) (fork 340 194 leaf leaf)) (fork 253 193 (fork 82 194 (fork 267 130 leaf leaf) (fork 338 194
  leaf leaf)) (fork 339 64 (fork 173 160 leaf (fork 189 65 leaf (fork 237 65 leaf (fork 253 65 leaf leaf))))
  (fork 341 193 (fork 248 64 (fork 175 194 leaf leaf) (fork 250 194 leaf (fork 504 64 (fork 171 160 leaf (fork
  175 194 leaf leaf)) leaf))) (fork 345 64 (fork 175 224 (fork 242 194 leaf (fork 244 194 leaf leaf)) (fork
  183 65 leaf (fork 239 65 leaf (fork 247 65 leaf leaf)))) (fork 347 193 (fork 228 64 leaf (fork 244 64 leaf
  (fork 500 64 (fork 173 194 leaf leaf) leaf))) (fork 371 64 (fork 173 160 leaf (fork 221 65 leaf leaf)) (fork
  373 193 (fork 216 64 (fork 175 194 leaf leaf) (fork 218 194 leaf (fork 472 64 (fork 171 160 leaf (fork 175
  194 leaf leaf)) leaf))) (fork 377 64 (fork 175 224 (fork 210 194 (fork 452 65 leaf leaf) (fork 212 194 leaf
  leaf)) (fork 215 65 leaf leaf)) (fork 379 64 (fork 173 193 (fork 468 194 leaf leaf) (fork 213 65 leaf leaf))
  leaf)))))))))))))))) (fork 431 192 (fork 213 160 (fork 122 161 leaf (fork 282 32 (fork 175 161 (fork 113 129
  leaf leaf) leaf) (fork 344 161 leaf (fork 346 161 leaf (fork 370 161 leaf (fork 376 161 leaf (fork 378 161
  leaf leaf))))))) (fork 214 160 (fork 376 32 (fork 173 96 (fork 466 33 leaf leaf) leaf) (fork 378 129 (fork
  212 161 leaf leaf) leaf)) (fork 218 160 (fork 117 161 (fork 290 129 leaf leaf) (fork 372 161 leaf leaf))
  (fork 245 160 (fork 90 161 leaf (fork 154 161 (fork 353 129 (fork 244 162 leaf leaf) leaf) (fork 282 161
  leaf (fork 338 129 (fork 244 161 leaf leaf) (fork 344 161 leaf (fork 346 161 leaf (fork 376 32 (fork 175 161
  leaf leaf) (fork 378 161 leaf leaf)))))))) (fork 246 160 (fork 282 32 (fork 173 96 (fork 500 64 leaf leaf)
  leaf) (fork 344 32 (fork 173 161 leaf leaf) (fork 346 129 (fork 244 161 leaf leaf) leaf))) (fork 250 160
  (fork 85 161 (fork 290 129 leaf leaf) (fork 340 32 (fork 175 161 (fork 57 96 leaf leaf) leaf) leaf)) (fork
  338 193 (fork 229 64 (fork 191 65 leaf leaf) (fork 249 195 leaf (fork 253 64 leaf (fork 505 194 (fork 164 1
  leaf leaf) leaf)))) (fork 340 193 (fork 249 64 (fork 175 194 leaf leaf) (fork 251 64 leaf (fork 505 64 (fork
  171 160 leaf (fork 175 194 leaf leaf)) leaf))) (fork 346 193 (fork 53 195 leaf (fork 229 64 leaf (fork 241
  195 leaf (fork 245 194 leaf (fork 497 194 (fork 164 64 leaf leaf) (fork 501 194 leaf leaf)))))) (fork 370 64
  (fork 173 65 leaf (fork 175 65 (fork 468 67 leaf leaf) (fork 221 65 leaf (fork 223 65 leaf leaf)))) (fork
  372 64 (fork 171 160 leaf (fork 175 193 (fork 217 194 leaf (fork 473 194 leaf leaf)) (fork 219 65 leaf (fork
  223 65 leaf leaf)))) (fork 378 64 (fork 173 193 (fork 465 194 leaf leaf) (fork 175 65 (fork 468 67 leaf
  leaf) (fork 213 65 leaf (fork 215 65 leaf leaf)))) leaf)))))))))))) (fork 437 129 (fork 90 131 (fork 239 133
  leaf (fork 367 133 leaf leaf)) (fork 94 130 (fork 203 134 (fork 290 142 leaf leaf) (fork 235 133 leaf leaf))
  (fork 106 131 (fork 223 133 leaf (fork 287 133 (fork 464 1 leaf leaf) (fork 351 133 leaf leaf))) (fork 110
  130 (fork 203 1 (fork 437 65 (fork 219 97 leaf leaf) (fork 469 193 (fork 155 131 (fork 283 3 leaf leaf)
  leaf) leaf)) (fork 219 134 leaf leaf)) (fork 202 130 (fork 95 134 leaf (fork 111 134 (fork 284 6 leaf (fork
  336 138 leaf leaf)) leaf)) (fork 206 130 (fork 91 1 (fork 373 133 leaf (fork 437 65 leaf leaf)) (fork 107 1
  (fork 373 193 leaf (fork 437 65 leaf leaf)) leaf)) (fork 218 130 (fork 111 134 leaf leaf) (fork 222 130
  (fork 107 134 leaf (fork 360 1 (fork 437 134 (fork 83 138 leaf leaf) leaf) leaf)) (fork 234 130 (fork 95 134
  leaf leaf) (fork 238 130 (fork 91 134 leaf (fork 344 2 (fork 181 194 (fork 483 3 leaf leaf) (fork 183 134
  leaf leaf)) leaf)) (fork 330 130 (fork 223 134 leaf (fork 239 134 (fork 284 6 leaf leaf) leaf)) (fork 334
  130 (fork 219 134 leaf (fork 235 134 leaf leaf)) (fork 346 130 (fork 111 134 leaf (fork 207 134 leaf (fork
  236 134 leaf (fork 239 133 leaf leaf)))) (fork 350 130 (fork 107 134 leaf (fork 203 134 leaf (fork 235 133
  leaf leaf))) (fork 362 131 (fork 95 1 (fork 181 133 leaf leaf) (fork 207 133 leaf (fork 220 135 leaf (fork
  223 133 leaf leaf)))) (fork 366 130 (fork 91 134 leaf (fork 203 134 leaf (fork 219 133 leaf leaf)))
  leaf)))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_8 : blocked 8 3 5 363219729929826746604772258122743965150173256874231971347332825060515391322536956618236647199642284730758248635943867909595614674944 :=
  checked (c := tree85_8) (by decide) (by decide +kernel)

def tree85_9 : Tree :=
  (fork 438 192 (fork 219 193 (fork 108 194 leaf (fork 300 194 (fork 369 64 leaf leaf) (fork 356 195 leaf
  (fork 364 194 leaf leaf)))) (fork 221 193 (fork 106 194 leaf (fork 354 195 leaf (fork 360 194 leaf (fork 362
  194 leaf leaf)))) (fork 223 193 (fork 106 194 (fork 293 64 leaf leaf) (fork 354 194 (fork 393 130 leaf leaf)
  (fork 356 194 (fork 393 64 leaf leaf) (fork 360 194 leaf (fork 362 194 leaf leaf))))) (fork 235 193 (fork 92
  194 leaf (fork 348 194 leaf leaf)) (fork 237 193 (fork 90 194 leaf (fork 282 194 (fork 327 130 leaf leaf)
  (fork 344 194 leaf (fork 346 194 leaf leaf)))) (fork 239 193 (fork 90 194 (fork 277 64 leaf leaf) (fork 282
  64 (fork 437 194 leaf leaf) (fork 344 194 leaf (fork 346 194 leaf leaf)))) (fork 251 193 (fork 300 194 (fork
  337 64 leaf leaf) (fork 332 194 leaf leaf)) (fork 253 193 (fork 74 129 leaf (fork 330 194 leaf leaf)) (fork
  331 193 (fork 156 64 leaf (fork 228 64 leaf (fork 252 64 leaf leaf))) (fork 333 193 (fork 226 64 (fork 183
  160 leaf leaf) (fork 248 64 leaf leaf)) (fork 345 64 (fork 175 65 leaf (fork 183 224 (fork 234 194 leaf
  (fork 236 194 leaf leaf)) (fork 239 65 leaf (fork 247 65 leaf leaf)))) (fork 347 193 (fork 228 64 leaf (fork
  236 64 leaf (fork 492 194 leaf leaf))) (fork 349 64 (fork 171 65 leaf (fork 183 224 (fork 106 194 leaf (fork
  202 194 leaf (fork 234 194 leaf leaf))) (fork 235 65 leaf (fork 247 160 leaf leaf)))) (fork 361 193 (fork
  156 64 leaf (fork 220 194 leaf (fork 476 64 (fork 183 194 leaf leaf) leaf))) (fork 363 193 (fork 156 64 leaf
  (fork 220 64 leaf (fork 476 194 leaf leaf))) (fork 365 193 (fork 216 194 leaf (fork 218 194 leaf (fork 472
  64 (fork 183 194 leaf leaf) leaf))) leaf)))))))))))))))) (fork 439 129 (fork 90 131 (fork 237 133 (fork 292
  132 leaf leaf) (fork 300 1 (fork 439 3 (fork 217 67 leaf (fork 218 130 leaf (fork 250 67 leaf leaf))) (fork
  501 130 leaf (fork 503 3 (fork 218 67 leaf leaf) leaf))) (fork 365 133 leaf (fork 492 133 leaf leaf))))
  (fork 106 131 (fork 221 133 (fork 276 132 leaf leaf) (fork 285 1 (fork 439 133 leaf (fork 471 65 leaf leaf))
  (fork 349 133 leaf (fork 476 133 leaf leaf)))) (fork 202 130 (fork 93 134 leaf (fork 109 134 (fork 286 132
  (fork 109 133 leaf leaf) (fork 336 138 leaf leaf)) leaf)) (fork 218 130 (fork 109 134 leaf (fork 364 134
  leaf leaf)) (fork 220 130 (fork 106 1 (fork 375 65 leaf (fork 439 134 (fork 269 6 leaf (fork 281 6 leaf
  leaf)) leaf)) (fork 354 134 (fork 45 6 (fork 475 1 leaf leaf) leaf) (fork 362 134 leaf leaf))) (fork 234 130
  (fork 93 134 leaf (fork 348 133 leaf leaf)) (fork 236 130 (fork 90 1 (fork 439 134 (fork 353 6 leaf leaf)
  leaf) (fork 282 134 (fork 209 2 leaf leaf) (fork 346 133 leaf leaf))) (fork 330 130 (fork 221 134 leaf (fork
  237 134 leaf (fork 252 1 (fork 183 193 leaf leaf) leaf))) (fork 346 130 (fork 109 134 leaf (fork 205 134
  leaf (fork 233 134 leaf (fork 236 134 leaf (fork 237 133 leaf leaf))))) (fork 348 130 (fork 233 1 (fork 183
  133 leaf leaf) (fork 234 133 leaf leaf)) (fork 362 130 (fork 93 134 leaf (fork 205 134 leaf (fork 217 134
  leaf (fork 220 134 leaf (fork 221 133 leaf leaf))))) (fork 364 1 (fork 183 193 (fork 89 192 (fork 238 161
  leaf leaf) (fork 473 225 leaf leaf)) (fork 187 131 leaf (fork 215 131 leaf (fork 219 5 leaf leaf))))
  leaf)))))))))))) (fork 442 192 (fork 213 193 (fork 110 129 (fork 213 1 (fork 443 161 leaf leaf) (fork 341
  130 leaf leaf)) (fork 360 194 (fork 399 64 leaf leaf) (fork 366 194 leaf leaf))) (fork 215 193 (fork 108 194
  leaf (fork 300 194 leaf (fork 360 195 (fork 61 1 leaf leaf) (fork 364 194 leaf leaf)))) (fork 221 193 (fork
  102 194 (fork 267 64 leaf leaf) (fork 358 194 (fork 267 64 leaf leaf) (fork 360 194 (fork 311 2 leaf (fork
  391 64 leaf leaf)) leaf))) (fork 223 193 (fork 116 194 (fork 297 64 leaf leaf) (fork 356 194 (fork 305 130
  leaf leaf) (fork 360 194 (fork 309 1 leaf (fork 389 64 leaf leaf)) (fork 372 194 (fork 297 1 leaf leaf)
  leaf)))) (fork 237 193 (fork 86 194 leaf (fork 278 195 (fork 91 64 (fork 435 65 leaf leaf) leaf) (fork 326
  194 (fork 275 66 leaf leaf) (fork 342 194 leaf leaf)))) (fork 239 193 (fork 84 129 (fork 239 1 leaf (fork
  367 1 leaf leaf)) (fork 340 194 leaf leaf)) (fork 245 193 (fork 78 194 (fork 291 64 leaf leaf) (fork 334 194
  (fork 291 64 leaf leaf) leaf)) (fork 247 193 (fork 92 194 (fork 297 64 leaf leaf) (fork 300 1 (fork 475 129
  leaf leaf) (fork 332 194 (fork 281 130 leaf leaf) (fork 348 194 (fork 297 1 leaf leaf) leaf)))) (fork 333
  193 (fork 230 64 (fork 187 194 leaf leaf) leaf) (fork 335 64 (fork 181 65 leaf (fork 245 65 leaf leaf))
  (fork 341 193 (fork 232 64 (fork 191 65 leaf leaf) (fork 238 194 leaf leaf)) (fork 343 193 (fork 232 64
  (fork 189 65 leaf leaf) (fork 236 64 leaf (fork 492 64 leaf leaf))) (fork 357 193 (fork 206 64 (fork 187 194
  leaf leaf) leaf) (fork 359 64 (fork 189 65 leaf (fork 221 65 leaf leaf)) (fork 365 193 (fork 198 64 (fork
  187 194 leaf leaf) (fork 214 194 leaf leaf)) (fork 367 64 (fork 181 65 leaf (fork 213 65 leaf leaf))
  leaf)))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_9 : blocked 8 3 5 13486265392203643476989406591671959133514829934627971821629212680109518041166563030466435511290534907865710850116266973376130303655936 :=
  checked (c := tree85_9) (by decide) (by decide +kernel)

def tree85_10 : Tree :=
  (fork 443 192 (fork 213 160 (fork 110 161 leaf (fork 326 129 (fork 236 161 leaf leaf) (fork 332 32 (fork 187
  96 (fork 486 33 leaf leaf) leaf) (fork 334 129 (fork 212 32 (fork 187 96 (fork 485 64 leaf leaf) leaf) leaf)
  (fork 356 161 leaf (fork 358 161 leaf (fork 364 161 leaf (fork 366 161 leaf leaf)))))))) (fork 214 160 (fork
  109 161 leaf (fork 332 32 (fork 187 96 (fork 486 33 leaf leaf) leaf) (fork 356 32 (fork 187 161 leaf leaf)
  (fork 364 32 (fork 187 161 leaf leaf) leaf)))) (fork 222 160 (fork 109 161 (fork 274 129 leaf (fork 310 129
  leaf (fork 390 129 leaf leaf))) (fork 356 32 leaf (fork 364 32 leaf leaf))) (fork 237 193 (fork 54 129 (fork
  364 194 leaf leaf) (fork 82 129 leaf (fork 86 129 leaf (fork 278 194 leaf (fork 310 194 leaf (fork 326 194
  leaf (fork 338 194 leaf (fork 342 194 leaf (fork 344 129 (fork 230 1 leaf (fork 238 1 (fork 437 65 leaf
  leaf) leaf)) (fork 406 129 (fork 236 1 leaf leaf) leaf)))))))))) (fork 238 160 (fork 85 161 (fork 266 129
  leaf (fork 290 129 leaf (fork 296 129 leaf leaf))) (fork 340 32 (fork 187 96 (fork 494 97 leaf leaf) leaf)
  leaf)) (fork 246 160 (fork 109 161 (fork 216 129 leaf (fork 274 129 leaf (fork 450 129 leaf (fork 464 129
  leaf leaf)))) (fork 332 32 leaf (fork 364 32 leaf leaf))) (fork 334 64 (fork 181 65 leaf (fork 187 65 (fork
  468 67 (fork 353 193 leaf leaf) leaf) (fork 245 65 leaf (fork 251 65 leaf leaf)))) (fork 340 193 (fork 233
  64 (fork 191 194 leaf leaf) (fork 239 64 leaf leaf)) (fork 342 193 (fork 45 195 (fork 248 64 leaf leaf)
  (fork 141 64 (fork 251 65 leaf leaf) (fork 233 64 leaf (fork 237 194 leaf (fork 493 194 leaf leaf))))) (fork
  358 64 (fork 187 65 (fork 468 67 leaf leaf) (fork 189 224 leaf (fork 219 65 leaf (fork 221 65 leaf leaf))))
  (fork 364 64 (fork 183 65 leaf (fork 187 193 (fork 209 194 leaf (fork 465 194 leaf leaf)) (fork 215 65 leaf
  (fork 219 160 leaf leaf)))) (fork 366 64 (fork 181 65 leaf (fork 187 65 (fork 468 67 leaf leaf) (fork 213 65
  leaf (fork 219 65 leaf leaf)))) leaf)))))))))))) (fork 445 129 (fork 86 130 (fork 203 134 (fork 290 138 leaf
  leaf) (fork 235 133 leaf leaf)) (fork 106 130 (fork 211 134 (fork 324 138 leaf leaf) (fork 212 134 (fork 323
  131 leaf leaf) (fork 215 133 leaf leaf))) (fork 202 130 (fork 87 134 leaf leaf) (fork 210 130 (fork 107 133
  (fork 292 131 leaf leaf) (fork 360 134 leaf leaf)) (fork 214 130 (fork 107 133 leaf (fork 360 134 leaf
  leaf)) (fork 230 130 leaf (fork 234 130 (fork 87 133 leaf leaf) (fork 330 130 (fork 215 133 leaf (fork 231
  133 (fork 148 1 leaf leaf) leaf)) (fork 338 130 (fork 231 133 (fork 168 1 leaf leaf) (fork 235 133 leaf
  leaf)) (fork 342 130 (fork 107 134 leaf (fork 203 133 leaf (fork 235 133 leaf leaf))) (fork 358 130 (fork
  203 134 leaf (fork 211 134 leaf leaf)) (fork 362 130 (fork 87 134 leaf (fork 211 134 leaf (fork 212 134 leaf
  (fork 215 133 leaf leaf)))) leaf)))))))))))) (fork 446 192 (fork 213 193 (fork 106 195 (fork 271 130 leaf
  leaf) (fork 354 195 (fork 47 64 (fork 443 130 (fork 329 2 leaf leaf) leaf) (fork 59 64 (fork 431 66 leaf
  leaf) leaf)) (fork 360 194 leaf (fork 362 194 leaf leaf)))) (fork 215 193 (fork 106 194 (fork 269 130 leaf
  leaf) (fork 108 194 (fork 393 64 leaf leaf) (fork 354 194 (fork 269 130 leaf (fork 393 66 leaf leaf)) (fork
  360 194 leaf (fork 362 194 leaf (fork 364 194 (fork 393 64 leaf leaf) leaf)))))) (fork 219 193 (fork 108 129
  (fork 211 1 leaf (fork 339 1 leaf leaf)) (fork 116 129 (fork 203 1 leaf (fork 331 1 leaf leaf)) (fork 356
  195 leaf (fork 364 64 (fork 437 65 leaf (fork 438 194 leaf leaf)) (fork 372 194 leaf leaf))))) (fork 235 193
  (fork 84 195 (fork 305 64 (fork 446 194 leaf leaf) leaf) (fork 340 194 leaf leaf)) (fork 237 193 (fork 82
  194 leaf (fork 338 194 leaf (fork 344 129 (fork 229 1 leaf (fork 235 1 (fork 437 65 leaf leaf) leaf))
  leaf))) (fork 245 193 (fork 74 194 (fork 291 130 leaf leaf) (fork 330 194 leaf (fork 344 129 (fork 229 1
  leaf (fork 235 1 leaf leaf)) leaf))) (fork 331 64 (fork 181 65 leaf (fork 189 65 leaf (fork 245 65 leaf
  (fork 253 65 leaf leaf)))) (fork 339 64 (fork 173 65 leaf (fork 189 224 (fork 234 194 leaf leaf) (fork 237
  65 leaf (fork 253 65 leaf leaf)))) (fork 341 193 (fork 226 64 (fork 191 194 leaf leaf) (fork 232 64 (fork
  191 194 leaf leaf) (fork 234 194 leaf (fork 488 64 (fork 187 160 leaf (fork 191 194 leaf leaf)) leaf))))
  (fork 357 193 (fork 202 194 leaf (fork 210 64 (fork 191 194 leaf leaf) (fork 216 64 leaf leaf))) (fork 361
  64 (fork 183 65 leaf (fork 191 224 (fork 210 194 (fork 452 65 leaf leaf) (fork 212 194 leaf leaf)) (fork 215
  65 leaf (fork 223 65 leaf leaf)))) (fork 363 193 (fork 148 64 leaf (fork 212 64 leaf (fork 468 64 (fork 189
  194 leaf leaf) leaf))) leaf)))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_10 : blocked 8 3 5 295278231745090299285662796954501842081166802779222961989355393417134710796067906351265114352466448509059774402545634785498431911624704 :=
  checked (c := tree85_10) (by decide) (by decide +kernel)

def tree85_11 : Tree :=
  (fork 447 192 (fork 213 160 (fork 106 161 leaf (fork 330 129 (fork 212 32 (fork 191 96 (fork 485 64 leaf
  leaf) leaf) leaf) (fork 354 129 (fork 212 161 leaf leaf) (fork 356 161 (fork 137 32 leaf leaf) (fork 360 161
  leaf (fork 362 161 leaf leaf)))))) (fork 214 160 (fork 354 129 (fork 212 161 leaf leaf) (fork 356 32 (fork
  187 161 (fork 457 33 leaf leaf) leaf) (fork 360 32 (fork 189 96 (fork 466 161 leaf leaf) leaf) (fork 362 129
  (fork 212 161 leaf leaf) leaf)))) (fork 218 160 (fork 356 32 leaf (fork 360 129 (fork 210 161 leaf (fork 212
  161 leaf leaf)) leaf)) (fork 234 160 (fork 85 161 (fork 270 129 leaf leaf) (fork 340 32 (fork 191 96 (fork
  489 64 leaf (fork 490 97 leaf leaf)) leaf) leaf)) (fork 330 193 (fork 149 194 leaf (fork 229 194 leaf (fork
  241 64 leaf (fork 245 64 leaf (fork 485 64 (fork 183 194 leaf (fork 191 194 leaf leaf)) leaf))))) (fork 338
  193 (fork 229 194 leaf (fork 233 194 leaf (fork 237 64 leaf (fork 485 64 (fork 175 194 leaf (fork 191 65
  leaf leaf)) (fork 489 194 (fork 164 64 leaf leaf) leaf))))) (fork 340 193 (fork 227 64 leaf (fork 233 64
  (fork 191 194 leaf leaf) (fork 235 64 leaf (fork 489 64 (fork 187 194 leaf (fork 191 194 leaf leaf))
  leaf)))) (fork 362 160 (fork 85 64 (fork 191 194 leaf leaf) (fork 212 64 (fork 191 65 (fork 468 67 leaf
  leaf) leaf) (fork 213 161 leaf (fork 214 64 (fork 189 193 (fork 465 161 leaf leaf) leaf) (fork 229 64 (fork
  191 65 (fork 468 67 leaf leaf) leaf) (fork 244 64 leaf leaf)))))) leaf)))))))) (fork 469 129 (fork 106 130
  (fork 188 134 (fork 271 6 leaf (fork 291 6 leaf leaf)) (fork 191 134 leaf leaf)) (fork 110 130 (fork 187 133
  leaf leaf) (fork 122 130 (fork 172 134 (fork 267 131 leaf leaf) (fork 175 134 leaf leaf)) (fork 126 130
  (fork 171 134 leaf leaf) (fork 170 130 (fork 127 134 leaf leaf) (fork 174 130 (fork 123 133 leaf (fork 376
  134 (fork 227 2 leaf leaf) leaf)) (fork 186 130 (fork 111 133 leaf leaf) (fork 190 130 (fork 107 133 leaf
  (fork 360 134 leaf leaf)) (fork 298 130 (fork 127 134 leaf (fork 191 134 (fork 368 6 leaf leaf) leaf)) (fork
  302 130 (fork 123 134 leaf (fork 187 134 (fork 368 6 leaf leaf) leaf)) (fork 314 130 (fork 111 134 leaf
  (fork 175 134 leaf leaf)) (fork 318 1 (fork 213 193 (fork 107 133 leaf (fork 395 130 (fork 107 133 leaf
  (fork 171 133 leaf leaf)) leaf)) (fork 235 5 leaf leaf)) (fork 362 130 (fork 188 134 (fork 271 6 leaf leaf)
  (fork 191 133 leaf leaf)) (fork 366 130 (fork 187 133 leaf leaf) (fork 378 130 (fork 172 134 leaf (fork 175
  133 leaf leaf)) (fork 382 130 (fork 171 133 leaf leaf) leaf)))))))))))))))) (fork 470 129 (fork 107 1 (fork
  437 65 leaf (fork 445 5 leaf (fork 469 193 (fork 188 133 leaf leaf) (fork 477 130 leaf leaf)))) (fork 109 1
  (fork 439 193 leaf (fork 443 5 leaf (fork 471 131 (fork 184 3 leaf (fork 315 135 leaf leaf)) (fork 475 193
  leaf leaf)))) (fork 123 1 (fork 429 5 leaf (fork 469 193 (fork 172 161 leaf leaf) leaf)) (fork 125 1 (fork
  427 5 leaf (fork 471 131 (fork 168 3 leaf (fork 299 133 leaf leaf)) leaf)) (fork 169 130 (fork 127 134 leaf
  leaf) (fork 171 130 (fork 125 133 leaf (fork 381 133 leaf leaf)) (fork 173 130 (fork 123 134 leaf (fork 379
  2 leaf leaf)) (fork 185 130 (fork 111 134 leaf (fork 355 134 leaf leaf)) (fork 187 130 (fork 109 134 leaf
  (fork 365 133 leaf leaf)) (fork 189 130 (fork 107 134 leaf (fork 355 2 leaf (fork 363 2 leaf leaf))) (fork
  299 1 (fork 213 193 leaf (fork 221 65 leaf (fork 245 65 leaf (fork 253 5 leaf leaf)))) (fork 301 130 (fork
  123 134 leaf (fork 155 134 leaf (fork 251 1 leaf leaf))) (fork 315 1 (fork 213 193 leaf (fork 237 5 leaf
  leaf)) (fork 317 1 (fork 215 193 (fork 106 133 leaf leaf) (fork 235 5 leaf leaf)) (fork 361 130 (fork 179
  134 leaf (fork 188 134 leaf (fork 191 1 leaf leaf))) (fork 363 130 (fork 157 1 leaf (fork 188 134 leaf (fork
  189 1 leaf leaf))) (fork 365 130 (fork 155 1 leaf (fork 179 1 leaf (fork 187 133 leaf leaf))) (fork 377 1
  (fork 175 5 leaf (fork 215 131 (fork 172 133 leaf leaf) leaf)) (fork 379 1 (fork 173 5 leaf (fork 213 193
  (fork 428 133 leaf leaf) leaf)) (fork 381 130 (fork 171 133 leaf leaf) leaf)))))))))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_11 : blocked 8 3 5 4572874216421303892991331841741737399688690237365071677925373343321327723356410101797066306254937424010435511516133785890092837391258263486464 :=
  checked (c := tree85_11) (by decide) (by decide +kernel)

def tree85_12 : Tree :=
  (fork 471 129 (fork 106 130 (fork 185 134 (fork 284 131 leaf (fork 292 6 leaf (fork 396 6 leaf leaf))) (fork
  188 134 leaf (fork 189 133 leaf (fork 316 2 (fork 215 134 leaf leaf) leaf)))) (fork 122 1 (fork 429 5 leaf
  (fork 431 65 leaf (fork 469 193 leaf (fork 471 65 (fork 141 64 (fork 342 192 leaf (fork 470 192 leaf leaf))
  (fork 172 97 (fork 353 96 leaf leaf) (fork 173 97 leaf leaf))) leaf)))) (fork 170 130 (fork 125 134 leaf
  (fork 380 134 leaf leaf)) (fork 172 130 (fork 122 134 leaf (fork 378 134 leaf leaf)) (fork 186 130 (fork 109
  134 leaf (fork 364 133 leaf leaf)) (fork 188 130 (fork 106 134 (fork 269 138 leaf leaf) (fork 354 2 (fork
  213 3 (fork 446 1 leaf leaf) (fork 215 3 leaf leaf)) (fork 362 134 leaf leaf))) (fork 298 130 (fork 125 134
  leaf (fork 189 134 (fork 368 6 (fork 203 1 leaf leaf) leaf) (fork 252 1 (fork 215 65 (fork 508 97 leaf leaf)
  leaf) leaf))) (fork 314 130 (fork 109 133 leaf (fork 173 134 leaf (fork 236 134 leaf leaf))) (fork 362 130
  (fork 185 133 (fork 52 132 leaf leaf) (fork 188 134 leaf (fork 189 133 leaf leaf))) (fork 364 1 (fork 183
  131 leaf (fork 187 5 leaf (fork 215 193 (fork 58 192 leaf (fork 441 225 leaf leaf)) (fork 219 131 leaf
  leaf)))) (fork 378 130 (fork 169 134 leaf (fork 172 134 leaf (fork 173 133 leaf leaf))) (fork 380 1 (fork
  171 5 leaf (fork 215 193 (fork 42 192 leaf (fork 425 161 leaf leaf)) leaf)) leaf)))))))))))) (fork 474 129
  (fork 109 1 (fork 439 5 leaf (fork 443 193 leaf (fork 471 131 leaf (fork 475 131 (fork 308 3 (fork 238 67
  leaf leaf) (fork 311 135 leaf leaf)) leaf)))) (fork 111 1 (fork 437 5 leaf (fork 469 130 leaf leaf)) (fork
  117 130 (fork 172 134 (fork 391 6 (fork 249 1 leaf leaf) leaf) (fork 175 133 leaf (fork 303 2 leaf leaf)))
  (fork 119 1 (fork 429 5 leaf (fork 477 65 leaf leaf)) (fork 165 130 (fork 127 2 leaf leaf) (fork 167 130
  (fork 125 1 leaf (fork 369 2 (fork 219 134 leaf leaf) leaf)) (fork 173 130 (fork 119 134 leaf (fork 375 2
  leaf leaf)) (fork 175 130 (fork 117 1 leaf (fork 369 2 (fork 219 134 leaf leaf) (fork 373 1 leaf leaf)))
  (fork 181 130 (fork 111 134 leaf (fork 367 2 leaf leaf)) (fork 183 130 (fork 109 1 leaf (fork 365 1 leaf
  leaf)) (fork 301 130 (fork 119 134 leaf (fork 151 1 (fork 251 65 leaf leaf) (fork 247 1 leaf leaf))) (fork
  303 1 (fork 213 65 leaf (fork 245 5 leaf leaf)) (fork 309 130 (fork 111 134 leaf (fork 239 1 leaf leaf))
  (fork 311 1 (fork 221 65 leaf (fork 237 5 leaf leaf)) (fork 357 130 (fork 179 134 leaf (fork 191 1 leaf
  leaf)) (fork 359 1 (fork 189 5 leaf (fork 221 65 leaf leaf)) (fork 365 1 (fork 183 5 leaf (fork 187 65 leaf
  (fork 215 65 leaf (fork 219 193 (fork 54 133 leaf leaf) leaf)))) (fork 367 1 (fork 181 5 leaf (fork 213 65
  leaf leaf)) (fork 373 130 (fork 172 134 (fork 391 6 (fork 249 1 leaf leaf) leaf) (fork 175 133 leaf leaf))
  (fork 375 1 (fork 173 5 leaf (fork 221 65 leaf leaf)) leaf)))))))))))))))))))) (fork 475 129 (fork 110 1
  (fork 437 5 leaf (fork 443 131 (fork 293 3 leaf leaf) (fork 469 65 leaf (fork 475 65 (fork 177 97 (fork 278
  64 leaf leaf) (fork 180 97 (fork 269 96 leaf leaf) (fork 181 97 leaf leaf))) leaf)))) (fork 118 1 (fork 427
  65 leaf (fork 429 5 leaf (fork 475 65 (fork 141 97 (fork 360 96 leaf leaf) (fork 172 97 (fork 305 96 leaf
  (fork 353 96 leaf leaf)) (fork 173 97 leaf leaf))) (fork 477 131 leaf leaf)))) (fork 166 130 (fork 109 134
  (fork 276 138 leaf leaf) (fork 117 134 (fork 396 6 leaf leaf) leaf)) (fork 172 130 (fork 117 134 (fork 390 6
  leaf leaf) (fork 118 134 leaf (fork 374 133 leaf leaf))) (fork 174 130 (fork 117 134 leaf (fork 372 134 leaf
  leaf)) (fork 180 130 (fork 109 134 (fork 290 131 (fork 365 133 leaf leaf) (fork 326 138 leaf leaf)) (fork
  110 134 leaf (fork 366 133 leaf leaf))) (fork 182 130 (fork 109 134 leaf (fork 364 133 leaf leaf)) (fork 302
  130 (fork 117 134 leaf (fork 181 134 leaf (fork 244 1 (fork 219 65 (fork 500 97 leaf leaf) leaf) leaf)))
  (fork 310 130 (fork 109 134 leaf (fork 173 134 leaf (fork 236 134 leaf leaf))) (fork 358 130 (fork 173 133
  leaf (fork 181 134 leaf (fork 188 134 leaf leaf))) (fork 364 1 (fork 183 5 leaf (fork 187 131 leaf (fork 215
  131 leaf (fork 219 193 (fork 53 137 (fork 134 9 leaf leaf) (fork 54 192 leaf (fork 433 161 (fork 22 33 leaf
  (fork 39 33 leaf (fork 134 33 leaf leaf))) leaf))) leaf)))) (fork 366 130 (fork 165 133 leaf (fork 180 134
  leaf (fork 181 133 leaf leaf))) (fork 372 130 (fork 173 134 (fork 390 6 (fork 243 1 leaf leaf) leaf) (fork
  174 134 leaf leaf)) (fork 374 130 (fork 165 134 leaf (fork 172 134 leaf (fork 173 133 leaf leaf)))
  leaf)))))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_12 : blocked 8 3 5 152429128433398058172929552235994448522880768684813044475544773419207604434558868169936821438647068904288424371162432758566795687465248305971200 :=
  checked (c := tree85_12) (by decide) (by decide +kernel)

def tree85_13 : Tree :=
  (fork 477 129 (fork 106 130 (fork 167 134 (fork 312 6 (fork 109 2 leaf leaf) leaf) (fork 179 134 (fork 278
  131 leaf (fork 292 6 leaf (fork 390 132 (fork 179 133 leaf leaf) leaf))) (fork 180 134 (fork 291 6 leaf
  leaf) (fork 183 134 leaf leaf)))) (fork 118 130 (fork 171 133 leaf leaf) (fork 166 130 (fork 107 134 (fork
  274 142 leaf (fork 312 138 (fork 402 2 leaf leaf) leaf)) leaf) (fork 170 130 (fork 119 134 leaf leaf) (fork
  178 130 (fork 107 134 (fork 270 142 leaf (fork 292 131 (fork 363 133 leaf leaf) (fork 326 138 leaf leaf)))
  (fork 360 134 (fork 143 142 leaf leaf) leaf)) (fork 182 130 (fork 107 133 leaf (fork 360 134 (fork 59 6
  (fork 406 2 (fork 221 138 leaf leaf) leaf) leaf) leaf)) (fork 298 130 (fork 119 134 leaf (fork 183 133 leaf
  leaf)) (fork 310 130 (fork 107 134 leaf (fork 171 134 leaf leaf)) (fork 358 130 (fork 171 133 leaf (fork 179
  134 leaf leaf)) (fork 362 130 (fork 167 134 leaf (fork 179 134 (fork 390 132 (fork 179 133 leaf leaf) leaf)
  (fork 180 134 leaf (fork 183 133 leaf leaf)))) (fork 370 130 (fork 167 134 leaf (fork 171 134 (fork 390 6
  leaf leaf) leaf)) (fork 374 130 (fork 171 133 leaf leaf) leaf)))))))))))) (fork 478 129 (fork 107 1 (fork
  437 5 leaf (fork 445 65 leaf (fork 469 130 leaf (fork 477 193 (fork 180 161 leaf (fork 306 192 leaf leaf))
  leaf)))) (fork 117 130 (fork 171 134 leaf (fork 299 133 leaf leaf)) (fork 165 130 (fork 123 1 (fork 479 134
  (fork 296 6 (fork 149 2 leaf leaf) leaf) leaf) (fork 371 2 leaf leaf)) (fork 169 130 (fork 119 1 (fork 479
  134 (fork 292 6 leaf leaf) leaf) (fork 371 2 (fork 221 134 leaf leaf) leaf)) (fork 171 130 (fork 117 133
  leaf (fork 369 2 (fork 223 134 leaf leaf) (fork 373 133 leaf leaf))) (fork 179 130 (fork 109 1 leaf (fork
  357 2 (fork 223 192 (fork 171 134 leaf leaf) leaf) (fork 361 134 leaf leaf))) (fork 181 130 (fork 107 134
  leaf (fork 355 2 leaf (fork 363 2 leaf leaf))) (fork 299 1 (fork 213 65 leaf (fork 221 193 (fork 114 133
  leaf leaf) (fork 245 5 leaf (fork 253 65 leaf leaf)))) (fork 309 130 (fork 107 134 leaf (fork 235 1 leaf
  leaf)) (fork 357 130 (fork 179 1 (fork 223 193 (fork 42 133 leaf leaf) leaf) (fork 187 1 leaf leaf)) (fork
  361 130 (fork 179 1 (fork 223 133 leaf leaf) (fork 180 1 (fork 223 133 leaf leaf) (fork 183 1 leaf leaf)))
  (fork 363 130 (fork 149 1 leaf (fork 180 133 leaf (fork 181 1 leaf leaf))) (fork 371 1 (fork 173 5 leaf
  (fork 221 65 leaf leaf)) (fork 373 130 (fork 171 133 leaf leaf) leaf)))))))))))))) (fork 479 129 (fork 106
  130 (fork 165 134 (fork 312 6 (fork 111 2 leaf leaf) leaf) (fork 180 134 leaf (fork 181 133 leaf (fork 308 2
  (fork 219 192 (fork 362 194 leaf leaf) (fork 223 134 leaf leaf)) leaf)))) (fork 170 130 (fork 117 134 leaf
  (fork 372 134 leaf leaf)) (fork 178 130 (fork 356 2 (fork 219 3 (fork 438 1 leaf leaf) (fork 223 3 (fork 426
  131 leaf leaf) leaf)) (fork 360 134 (fork 141 2 (fork 215 6 leaf leaf) leaf) leaf)) (fork 180 130 (fork 106
  134 leaf (fork 354 2 (fork 221 3 (fork 438 1 leaf leaf) (fork 223 3 leaf leaf)) (fork 362 134 leaf leaf)))
  (fork 298 130 (fork 117 134 leaf (fork 181 134 leaf (fork 244 1 (fork 223 65 (fork 500 97 leaf leaf) leaf)
  leaf))) (fork 362 130 (fork 165 134 leaf (fork 180 134 leaf (fork 181 133 leaf leaf))) (fork 370 130 (fork
  165 134 leaf (fork 169 134 leaf (fork 172 134 leaf leaf))) (fork 372 130 (fork 169 134 leaf (fork 170 134
  leaf leaf)) leaf)))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_13 : blocked 8 3 5 2731529981526493202458897576069020517530023374831849757001762339672200271467294917605267840180555474764848564731230795033516978719377249643003904 :=
  checked (c := tree85_13) (by decide) (by decide +kernel)

def tree85_14 : Tree :=
  (fork 490 192 (fork 181 193 (fork 94 194 leaf (fork 286 194 (fork 323 66 leaf leaf) (fork 344 194 (fork 271
  130 leaf leaf) (fork 350 194 leaf leaf)))) (fork 183 193 (fork 92 195 (fork 353 197 leaf leaf) (fork 332 195
  leaf (fork 344 195 (fork 109 1 leaf leaf) (fork 348 194 leaf leaf)))) (fork 189 193 (fork 86 194 leaf (fork
  278 194 (fork 323 66 leaf leaf) (fork 326 195 leaf (fork 342 194 leaf leaf)))) (fork 191 193 (fork 84 195
  (fork 353 64 (fork 490 194 leaf leaf) leaf) (fork 340 194 leaf leaf)) (fork 213 193 (fork 62 194 leaf (fork
  318 194 leaf leaf)) (fork 215 193 (fork 124 194 (fork 417 64 leaf leaf) (fork 316 195 (fork 393 64 (fork 362
  1 (fork 171 3 leaf leaf) leaf) leaf) (fork 380 194 (fork 417 64 leaf leaf) (fork 444 1 (fork 363 129 leaf
  leaf) leaf)))) (fork 221 193 (fork 54 194 leaf (fork 310 194 leaf leaf)) (fork 223 193 (fork 116 194 (fork
  417 64 leaf leaf) (fork 308 195 (fork 393 64 (fork 362 1 (fork 171 3 leaf leaf) leaf) leaf) (fork 372 194
  (fork 417 64 leaf leaf) (fork 436 1 (fork 363 129 leaf leaf) leaf)))) (fork 309 193 (fork 94 64 (fork 235
  194 leaf leaf) (fork 158 64 (fork 235 194 leaf leaf) leaf)) (fork 311 64 (fork 221 65 leaf (fork 237 65 leaf
  leaf)) (fork 317 64 (fork 215 65 leaf (fork 235 160 (fork 87 194 (fork 148 65 leaf leaf) leaf) leaf)) (fork
  319 64 (fork 213 65 leaf leaf) (fork 341 193 (fork 62 64 (fork 171 194 leaf (fork 235 194 leaf leaf)) (fork
  184 64 (fork 239 65 leaf leaf) (fork 190 194 leaf leaf))) (fork 343 193 (fork 184 64 (fork 237 65 leaf leaf)
  (fork 188 64 leaf (fork 444 64 leaf leaf))) (fork 349 193 (fork 54 64 (fork 171 194 leaf (fork 235 194 leaf
  leaf)) (fork 182 194 leaf leaf)) (fork 351 64 (fork 181 65 leaf (fork 245 65 leaf leaf))
  leaf)))))))))))))))) (fork 491 192 (fork 181 193 (fork 78 129 leaf (fork 90 129 leaf (fork 94 129 leaf (fork
  282 194 leaf (fork 286 194 leaf (fork 334 195 leaf (fork 344 129 (fork 182 194 leaf leaf) (fork 346 194 leaf
  (fork 350 194 leaf (fork 478 194 leaf leaf)))))))))) (fork 182 160 (fork 93 161 (fork 290 32 leaf leaf)
  (fork 348 32 (fork 235 161 leaf leaf) leaf)) (fork 189 193 (fork 82 129 leaf (fork 86 129 leaf (fork 102 129
  leaf (fork 278 194 leaf (fork 326 194 leaf (fork 338 194 leaf (fork 342 194 leaf (fork 358 129 (fork 188 1
  leaf leaf) (fork 454 129 (fork 188 1 (fork 363 195 (fork 83 131 leaf leaf) leaf) leaf) (fork 470 194 leaf
  leaf)))))))))) (fork 190 160 (fork 85 161 (fork 290 129 leaf leaf) (fork 340 32 (fork 235 96 (fork 446 64
  leaf leaf) leaf) leaf)) (fork 214 160 (fork 189 161 (fork 322 129 leaf (fork 328 32 leaf leaf)) (fork 316 32
  leaf leaf)) (fork 222 160 (fork 181 161 (fork 322 129 leaf (fork 328 32 leaf leaf)) (fork 308 32 leaf leaf))
  (fork 310 64 (fork 219 65 leaf (fork 221 65 leaf (fork 235 65 (fork 348 67 leaf leaf) (fork 237 160 leaf
  leaf)))) (fork 318 64 (fork 213 65 leaf (fork 235 65 (fork 340 67 leaf leaf) leaf)) (fork 340 193 (fork 63
  64 (fork 235 194 leaf leaf) (fork 185 64 (fork 239 194 leaf leaf) (fork 191 64 leaf leaf))) (fork 342 160
  (fork 157 64 (fork 235 65 (fork 444 67 leaf leaf) leaf) (fork 181 64 (fork 235 65 (fork 444 67 leaf leaf)
  leaf) (fork 188 161 leaf (fork 189 161 leaf leaf)))) (fork 348 64 (fork 171 193 leaf (fork 183 65 leaf (fork
  235 224 (fork 181 194 leaf (fork 182 194 leaf leaf)) (fork 247 65 leaf leaf)))) (fork 350 64 (fork 171 65
  leaf (fork 181 65 leaf (fork 235 65 (fork 436 67 leaf leaf) (fork 245 65 leaf leaf)))) leaf))))))))))))
  (fork 493 129 (fork 86 130 (fork 155 134 (fork 290 138 leaf (fork 432 6 leaf leaf)) (fork 179 134 (fork 266
  138 leaf (fork 376 6 leaf (fork 408 6 leaf leaf))) (fork 187 134 leaf leaf))) (fork 90 130 (fork 151 134
  (fork 368 6 leaf leaf) (fork 179 133 (fork 292 132 leaf leaf) (fork 180 134 (fork 275 6 leaf (fork 327 6
  leaf leaf)) (fork 183 134 leaf leaf)))) (fork 150 130 (fork 91 134 (fork 290 142 leaf (fork 368 138 leaf
  leaf)) leaf) (fork 154 130 (fork 87 134 (fork 432 6 leaf leaf) leaf) (fork 178 130 (fork 87 134 (fork 376
  132 (fork 87 133 leaf leaf) (fork 408 6 leaf leaf)) (fork 91 134 (fork 276 132 (fork 91 133 leaf leaf) leaf)
  (fork 344 2 (fork 237 3 (fork 438 131 leaf leaf) (fork 239 3 leaf leaf)) leaf))) (fork 182 130 (fork 91 134
  leaf (fork 344 2 (fork 237 3 (fork 438 194 leaf leaf) (fork 239 3 leaf leaf)) leaf)) (fork 186 130 (fork 87
  133 leaf leaf) (fork 310 130 (fork 91 134 leaf (fork 155 1 (fork 237 134 (fork 328 6 leaf leaf) leaf) leaf))
  (fork 314 130 (fork 87 134 leaf (fork 151 1 (fork 237 133 leaf leaf) leaf)) (fork 338 130 (fork 183 134
  (fork 408 6 leaf leaf) (fork 187 133 leaf leaf)) (fork 342 130 (fork 155 134 (fork 432 6 leaf leaf) (fork
  179 134 (fork 408 6 leaf leaf) (fork 187 133 leaf leaf))) (fork 346 130 (fork 151 134 leaf (fork 179 133
  leaf (fork 180 134 leaf (fork 183 133 leaf leaf)))) leaf)))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_14 : blocked 8 3 5 35163375670759336494282311196390225267952209478978235043277543993220187266065839945035127944907173563144290552151524200294325998051503245690052542464 :=
  checked (c := tree85_14) (by decide) (by decide +kernel)

def tree85_15 : Tree :=
  (fork 494 192 (fork 181 193 (fork 90 194 leaf (fork 282 194 (fork 451 130 leaf leaf) (fork 344 195 (fork 99
  130 (fork 345 2 leaf leaf) leaf) (fork 346 194 leaf leaf)))) (fork 183 193 (fork 90 129 (fork 181 225 (fork
  353 1 leaf leaf) (fork 309 1 leaf leaf)) (fork 92 194 (fork 353 64 leaf leaf) (fork 282 194 (fork 333 64
  leaf (fork 353 130 leaf leaf)) (fork 344 195 leaf (fork 346 195 leaf (fork 348 194 leaf leaf)))))) (fork 187
  193 (fork 84 195 (fork 269 64 (fork 494 194 leaf leaf) (fork 353 64 (fork 494 194 leaf leaf) leaf)) (fork
  340 194 leaf leaf)) (fork 189 193 (fork 82 194 (fork 267 130 leaf leaf) (fork 338 194 leaf leaf)) (fork 213
  224 (fork 315 32 (fork 494 160 leaf leaf) (fork 379 64 (fork 430 194 leaf (fork 431 194 leaf leaf)) (fork
  443 96 (fork 85 97 leaf (fork 213 225 leaf leaf)) leaf))) (fork 219 193 (fork 116 194 (fork 269 64 leaf
  (fork 417 64 leaf leaf)) (fork 308 195 leaf (fork 372 194 (fork 417 64 leaf leaf) (fork 436 195 (fork 353 64
  leaf leaf) leaf)))) (fork 309 193 (fork 90 64 (fork 239 194 leaf leaf) (fork 154 64 (fork 239 194 leaf leaf)
  (fork 216 64 leaf leaf))) (fork 315 64 (fork 213 65 leaf (fork 237 224 leaf leaf)) (fork 339 64 (fork 173 65
  leaf (fork 189 65 leaf (fork 237 160 leaf (fork 253 65 leaf leaf)))) (fork 341 193 (fork 58 195 (fork 143 64
  leaf leaf) (fork 184 195 leaf (fork 186 194 leaf (fork 440 64 (fork 235 160 leaf (fork 239 194 leaf leaf))
  leaf)))) (fork 345 64 (fork 175 65 leaf (fork 183 65 leaf (fork 239 224 (fork 178 194 leaf (fork 180 194
  leaf leaf)) (fork 247 65 leaf leaf)))) (fork 347 193 (fork 164 64 leaf (fork 180 64 leaf (fork 436 194 leaf
  leaf))) leaf)))))))))))) (fork 495 192 (fork 181 160 (fork 90 161 leaf (fork 122 161 leaf (fork 218 161 leaf
  (fork 282 161 leaf (fork 314 129 (fork 340 130 leaf leaf) (fork 338 161 leaf (fork 344 161 leaf (fork 346
  161 leaf leaf)))))))) (fork 182 160 (fork 282 129 (fork 180 161 leaf leaf) (fork 344 32 (fork 237 96 (fork
  434 33 leaf leaf) leaf) (fork 346 129 (fork 180 161 leaf leaf) leaf))) (fork 186 160 (fork 85 161 (fork 296
  129 leaf leaf) (fork 340 32 (fork 239 161 leaf leaf) leaf)) (fork 218 160 (fork 181 161 (fork 98 129 leaf
  (fork 328 129 leaf (fork 354 129 leaf leaf))) (fork 308 32 leaf leaf)) (fork 314 64 (fork 213 65 leaf (fork
  215 65 leaf (fork 237 193 leaf (fork 239 65 (fork 340 67 leaf leaf) leaf)))) (fork 338 193 (fork 61 64 (fork
  239 194 leaf leaf) (fork 165 64 (fork 255 65 leaf leaf) (fork 185 64 (fork 239 194 leaf leaf) (fork 189 64
  leaf (fork 441 194 (fork 228 64 leaf leaf) leaf))))) (fork 340 193 (fork 59 64 (fork 239 194 leaf leaf)
  (fork 185 195 leaf (fork 187 64 leaf (fork 441 129 (fork 338 160 (fork 185 161 leaf leaf) (fork 340 64 (fork
  235 65 leaf (fork 239 194 leaf leaf)) leaf)) leaf)))) (fork 346 193 (fork 53 194 leaf (fork 165 64 leaf
  (fork 177 64 (fork 239 194 leaf leaf) (fork 181 194 leaf (fork 433 194 (fork 228 64 leaf leaf) (fork 437 194
  leaf leaf)))))) leaf)))))))) (fork 501 129 (fork 90 130 (fork 172 134 (fork 267 131 leaf (fork 287 6 leaf
  leaf)) (fork 175 134 leaf leaf)) (fork 94 130 (fork 171 134 leaf leaf) (fork 154 130 leaf (fork 158 130 leaf
  (fork 170 130 (fork 95 134 leaf leaf) (fork 174 130 (fork 91 134 leaf (fork 344 134 (fork 147 2 leaf leaf)
  leaf)) (fork 298 130 (fork 95 134 leaf (fork 159 134 (fork 336 138 leaf leaf) leaf)) (fork 302 130 (fork 91
  134 leaf (fork 155 134 (fork 336 138 leaf leaf) leaf)) (fork 330 130 (fork 159 134 leaf (fork 175 133 (fork
  60 1 leaf leaf) leaf)) (fork 334 130 (fork 155 134 leaf (fork 171 133 leaf leaf)) (fork 346 130 (fork 172
  134 leaf (fork 175 133 leaf leaf)) (fork 350 130 (fork 171 133 leaf leaf) leaf)))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_15 : blocked 8 3 5 6700221400537415390183247660693992014693439187994398240973612019071773864515818229526693470229585071668221181573599520346991571992359163906031829909504 :=
  checked (c := tree85_15) (by decide) (by decide +kernel)

def tree85_16 : Tree :=
  (fork 502 129 (fork 91 1 (fork 429 5 leaf (fork 437 130 leaf (fork 493 65 leaf (fork 501 193 (fork 172 161
  leaf leaf) leaf)))) (fork 93 130 (fork 171 134 leaf (fork 299 133 leaf leaf)) (fork 155 130 (fork 109 1 leaf
  (fork 301 2 (fork 247 192 (fork 347 194 leaf leaf) leaf) (fork 333 2 (fork 247 192 (fork 171 134 leaf leaf)
  leaf) leaf))) (fork 157 130 (fork 107 134 leaf (fork 299 2 leaf (fork 331 2 leaf leaf))) (fork 169 130 (fork
  95 134 leaf leaf) (fork 171 130 (fork 93 134 leaf (fork 285 134 leaf (fork 349 133 leaf leaf))) (fork 173
  130 (fork 91 134 leaf (fork 283 2 leaf (fork 347 2 leaf leaf))) (fork 299 130 (fork 93 134 leaf (fork 157 1
  leaf (fork 221 1 leaf leaf))) (fork 301 130 (fork 91 134 leaf (fork 155 1 (fork 247 131 (fork 91 133 leaf
  leaf) leaf) (fork 219 1 leaf leaf))) (fork 331 1 (fork 181 65 leaf (fork 189 5 leaf (fork 245 65 leaf (fork
  253 65 leaf leaf)))) (fork 333 130 (fork 155 1 (fork 247 193 (fork 42 133 leaf leaf) leaf) (fork 187 1 leaf
  leaf)) (fork 345 130 (fork 172 134 leaf (fork 175 1 leaf leaf)) (fork 347 130 (fork 165 1 leaf (fork 172 134
  leaf (fork 173 1 leaf leaf))) (fork 349 130 (fork 171 133 leaf leaf) leaf)))))))))))))) (fork 503 129 (fork
  90 130 (fork 169 134 (fork 270 138 leaf (fork 316 6 (fork 211 1 leaf leaf) leaf)) (fork 172 134 leaf (fork
  173 133 leaf (fork 300 2 (fork 215 194 (fork 409 66 leaf leaf) (fork 247 134 leaf leaf)) leaf)))) (fork 154
  130 (fork 300 2 (fork 215 134 leaf (fork 247 3 (fork 346 134 leaf leaf) leaf)) (fork 332 2 (fork 183 134
  leaf (fork 247 3 (fork 426 131 leaf leaf) leaf)) leaf)) (fork 170 130 (fork 93 134 leaf (fork 348 134 leaf
  leaf)) (fork 172 130 (fork 90 134 leaf (fork 282 192 (fork 173 134 leaf (fork 174 194 (fork 85 2 leaf leaf)
  leaf)) (fork 346 134 leaf leaf))) (fork 298 130 (fork 93 134 leaf (fork 157 1 (fork 215 65 leaf (fork 247
  133 leaf leaf)) (fork 220 134 leaf leaf))) (fork 330 130 (fork 157 134 (fork 292 138 leaf leaf) (fork 173
  133 leaf (fork 188 1 (fork 247 134 (fork 281 6 leaf leaf) leaf) leaf))) (fork 346 130 (fork 169 133 leaf
  (fork 172 134 leaf (fork 173 133 leaf leaf))) (fork 348 130 (fork 169 134 leaf (fork 170 134 leaf leaf))
  leaf)))))))) (fork 506 192 (fork 173 193 (fork 86 194 leaf (fork 278 194 (fork 323 66 leaf leaf) (fork 326
  194 (fork 275 66 leaf leaf) (fork 342 194 leaf leaf)))) (fork 175 193 (fork 84 195 (fork 281 129 (fork 175 1
  leaf leaf) leaf) (fork 340 194 leaf leaf)) (fork 181 193 (fork 78 194 (fork 355 64 leaf leaf) (fork 334 194
  leaf leaf)) (fork 183 193 (fork 92 129 (fork 167 1 leaf (fork 303 1 leaf leaf)) (fork 108 129 (fork 151 1
  leaf (fork 343 1 leaf leaf)) (fork 332 195 (fork 481 64 (fork 474 194 leaf leaf) leaf) (fork 348 194 leaf
  (fork 364 195 (fork 89 1 leaf leaf) leaf))))) (fork 213 193 (fork 46 194 (fork 355 64 leaf leaf) (fork 302
  194 leaf leaf)) (fork 215 193 (fork 108 129 (fork 151 1 leaf (fork 343 1 leaf leaf)) (fork 300 195 leaf
  (fork 364 195 (fork 57 1 leaf leaf) (fork 428 1 (fork 379 129 leaf leaf) leaf)))) (fork 301 193 (fork 86 64
  (fork 251 194 leaf leaf) (fork 150 64 (fork 251 194 leaf leaf) leaf)) (fork 303 64 (fork 213 65 leaf (fork
  245 65 leaf leaf)) (fork 333 193 (fork 150 64 (fork 251 160 leaf leaf) (fork 166 194 leaf leaf)) (fork 335
  64 (fork 181 65 leaf (fork 245 65 leaf leaf)) (fork 341 193 (fork 46 195 (fork 395 64 leaf leaf) (fork 142
  64 (fork 251 194 leaf leaf) (fork 168 195 leaf (fork 174 194 leaf leaf)))) (fork 343 193 (fork 168 195 leaf
  (fork 172 64 leaf (fork 428 64 leaf leaf))) leaf)))))))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_16 : blocked 8 3 5 248777686200106782121002416958897535568464795499272924000730143975306168526755266171128527016768715943467387993694565396700511497487289872052968096792576 :=
  checked (c := tree85_16) (by decide) (by decide +kernel)

def tree85_17 : Tree :=
  (fork 507 192 (fork 173 129 (fork 86 65 leaf (fork 150 160 leaf (fork 166 193 (fork 344 1 leaf leaf) (fork
  172 130 (fork 86 134 leaf (fork 278 194 leaf (fork 326 194 leaf (fork 342 134 leaf leaf)))) (fork 174 193
  (fork 344 194 leaf leaf) (fork 302 193 leaf (fork 334 130 leaf (fork 340 65 leaf (fork 342 65 leaf
  leaf))))))))) (fork 174 160 (fork 85 161 (fork 266 129 leaf leaf) (fork 340 32 (fork 251 96 (fork 430 64
  leaf leaf) leaf) leaf)) (fork 182 160 (fork 300 32 (fork 219 96 (fork 406 64 leaf leaf) leaf) (fork 332 32
  leaf leaf)) (fork 214 160 (fork 173 161 (fork 88 129 leaf (fork 322 129 leaf (fork 344 129 leaf (fork 368 32
  leaf leaf)))) (fork 300 32 leaf (fork 332 32 (fork 187 96 (fork 406 161 leaf leaf) leaf) leaf))) (fork 302
  64 (fork 213 65 leaf (fork 219 193 (fork 405 194 leaf leaf) (fork 245 65 leaf (fork 251 65 (fork 340 67
  (fork 417 96 (fork 302 97 leaf leaf) leaf) leaf) leaf)))) (fork 334 64 (fork 181 65 leaf (fork 187 193 (fork
  405 194 leaf leaf) (fork 245 65 leaf (fork 251 65 leaf leaf)))) (fork 340 193 (fork 47 64 (fork 251 194 leaf
  leaf) (fork 143 64 leaf (fork 169 195 leaf (fork 175 64 leaf leaf)))) (fork 342 160 (fork 165 64 (fork 251
  65 (fork 428 67 leaf leaf) leaf) (fork 172 161 leaf (fork 173 161 leaf leaf))) leaf)))))))) (fork 509 129
  (fork 86 130 (fork 171 134 leaf leaf) (fork 150 130 leaf (fork 166 130 leaf (fork 170 130 (fork 87 134 leaf
  leaf) (fork 298 130 (fork 87 134 leaf (fork 151 134 (fork 324 138 leaf leaf) leaf)) (fork 330 130 (fork 151
  134 (fork 292 6 (fork 123 1 leaf leaf) leaf) (fork 167 134 (fork 276 6 (fork 123 1 leaf leaf) leaf) leaf))
  (fork 338 130 (fork 167 134 leaf (fork 171 133 leaf leaf)) (fork 342 130 (fork 171 133 leaf leaf)
  leaf)))))))) (fork 510 192 (fork 171 193 (fork 84 194 leaf (fork 340 194 leaf leaf)) (fork 173 193 (fork 82
  194 leaf (fork 338 194 leaf (fork 344 194 (fork 451 64 leaf leaf) leaf))) (fork 181 193 (fork 74 194 leaf
  (fork 330 194 leaf (fork 344 194 (fork 271 130 leaf (fork 451 64 leaf leaf)) (fork 360 194 (fork 451 64 leaf
  leaf) leaf)))) (fork 213 193 (fork 42 194 leaf (fork 298 194 leaf (fork 360 194 (fork 419 64 leaf leaf)
  (fork 424 195 (fork 99 131 leaf (fork 123 64 leaf leaf)) leaf)))) (fork 299 64 (fork 213 65 leaf (fork 221
  65 leaf (fork 245 65 leaf (fork 253 224 leaf leaf)))) (fork 331 64 (fork 181 65 leaf (fork 189 65 leaf (fork
  245 65 leaf (fork 253 65 leaf leaf)))) (fork 339 64 (fork 173 65 leaf (fork 189 65 leaf (fork 237 65 leaf
  (fork 253 224 (fork 170 194 leaf leaf) leaf)))) (fork 341 193 (fork 42 195 (fork 399 64 leaf leaf) (fork 138
  64 (fork 255 194 leaf leaf) (fork 162 194 leaf (fork 168 194 leaf (fork 170 194 leaf (fork 424 194 (fork 227
  64 leaf leaf) leaf)))))) leaf)))))))) leaf)))
set_option maxHeartbeats 1500000 in
theorem pass85_17 : blocked 8 3 5 5446921971539180071701947655521124989288492364615659809700196836511966637217378459325761433630304517499075442388259958159337514892353294040738669908721664 :=
  checked (c := tree85_17) (by decide) (by decide +kernel)

def tree85_18 : Tree :=
  (fork 511 129 (fork 170 130 (fork 85 134 leaf (fork 340 134 leaf leaf)) (fork 298 130 (fork 85 134 leaf
  (fork 149 134 leaf (fork 212 134 leaf leaf))) (fork 330 130 (fork 149 133 leaf (fork 165 133 leaf (fork 180
  134 leaf leaf))) (fork 338 130 (fork 165 134 leaf (fork 169 134 leaf (fork 172 134 leaf leaf))) (fork 340
  130 (fork 169 134 leaf (fork 170 133 leaf leaf)) leaf))))) leaf)
set_option maxHeartbeats 1500000 in
theorem pass85_18 : blocked 8 3 5 6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042048 :=
  checked (c := tree85_18) (by decide) (by decide +kernel)

theorem passed85 : blocked 8 3 5 12406339010375325562822082289157292908589290054777949686756565877930762518169594250474732962126096770697664040580249408317332777204576080676922310816432128 :=
  (combine (combine (combine (combine (combine pass85_0 pass85_1) (combine pass85_2 pass85_3)) (combine
    (combine pass85_4 pass85_5) (combine pass85_6 pass85_7))) (combine (combine (combine pass85_8 pass85_9)
    (combine pass85_10 pass85_11)) (combine (combine pass85_12 pass85_13) (combine pass85_14 pass85_15))))
    (combine (combine pass85_16 pass85_17) pass85_18))
theorem all_obstructions : Obstructions := by
  refine ⟨?_,missing (by decide) (by decide) passed62 (by decide +kernel),missing (by decide) (by decide) passed73 (by decide +kernel),
    missing (by decide) (by decide) passed84 (by decide +kernel),missing (by decide) (by decide) passed85 (by decide +kernel)⟩
  rintro ⟨p,hp⟩
  exact excluded (by decide) passed52 (by decide +kernel) ⟨p,fun u hu => hp.1 _ hu.1,
    fun u v hu hv => hp.2 u v hu.1 hv.1⟩

end InfoTheory.PaperProofs.SymbolPairFCC.Refutation
