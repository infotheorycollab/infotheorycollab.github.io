module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Bisection
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
noncomputable section

/-! ## LastPacket -/

/-! ## LastPacket -/

open MeasureTheory Real Filter Set Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n k l B K M : ℕ} {e b s D C : ℝ}

structure Packet (k B M : ℕ) where
  id : Fin M
  q : Fin k → Fin B
  m : Fin k → ℤ
  r : Fin k → ℤ

def Packet.size (p : Packet k B M) (n R : ℝ) :=
  (∀ i, |(p.r i:ℝ)| < 2^Stage.Pivot.width (4*n^2) ∧ (payload (p.m i):ℝ) < 2^Stage.Pivot.width (4*n^2) ∧
    |(p.m i:ℝ)| < 2^payload (p.m i)) ∧
    (bitCost (n^2) p.m:ℝ) ≤ R/(2*Real.log 2) + 30*k*Real.log n

abbrev Bank (M K B n : ℕ) := Fin M → Block.Source K B n

def address (h : k ≤ K) : Fin k ↪ Fin K := ⟨Fin.castLE h,by
  intro i j h;exact Fin.ext (congrArg (@Fin.val K) h)⟩

def read (h : k ≤ K) (mesh : Bool) (Z : Bank M K B n) (v : Packet k B M) :=
  Block.word mesh (address h) (Z v.id) v.q (recover v.m v.r)

structure Last (n k l K : ℕ) where
  A : Schedule.Data n
  U : Rotation n
  s : ℝ
  e : ℝ
  D : ℝ
  b : ℝ
  mesh : Bool
  le : k ≤ K
  u : Block.Basis k l n
  modes : Schedule.Modes A s e u
  target : 0 < D
  budget : 0 < b

namespace Last
variable (Q : Last n k l K)

def a := fun i : Fin k => Q.A.x (Q.u (.inl i))
def y (z : Vec n) := fun i : Fin k => z (Q.u (.inl i))
def cost (z : Vec n) := Stage.energy (Stage.weight Q.A.x Q.s) z
def R := (n:ℝ)*Schedule.f Q.A Q.s

variable [NeZero B] (Z : Bank M K B n)
def G (j : Fin M) := unscale n (Block.top Q.mesh (address Q.le) Q.u Q.U (Z j))
def test (j : Fin M) := Block.passes Q.b (Block.top Q.mesh (address Q.le) Q.u Q.U (Z j))
def valid (j : Fin M) := 0 < (k:ℝ) → Q.test Z j
def event (j : Fin M) :=
  Block.admissible Q.mesh (address Q.le) Q.u Q.U (fun i => Q.A.x (Q.u (.inr i)))
    Q.b Q.e (Schedule.p Q.A Q.s) (Z j)
def ready := 0 < (k:ℝ) → ∃ j, Q.event Z j

theorem good (j : Fin M) (h : Q.test Z j) :
    Stage.Pivot.Good (Real.sqrt n • Q.G Z j) (Real.sqrt Q.b) := by
  have hn : 0 < (n:ℝ) := by linarith [Q.A.dim]
  rw [G,unscale,smul_inv_smul₀ (Real.sqrt_pos.mpr hn).ne']
  exact h.2.2.2

def solver (j : Fin M) (h : 0 < (k:ℝ) ∧ Q.test Z j) :
    Solver Q.a n Q.e Q.D Q.b (Q.G Z j) :=
  Classical.choice (exists_solver (Q.modes.params h.1 Q.target Q.budget) (Q.good Z j h.2))

def make (j : Fin M) (z : Vec n) : Packet k B M := by
  classical
  exact if h : 0 < (k:ℝ) ∧ Q.test Z j then
    ⟨j,Block.winners Q.mesh (address Q.le) Q.u Q.U (Z j),
      (Q.solver Z j h).m (Q.y z),(Q.solver Z j h).r⟩
  else ⟨j,fun _ => 0,fun _ => 0,fun _ => 0⟩

theorem make_measurable (j : Fin M) :
    Measurable (fun z => read Q.le Q.mesh Z (Q.make Z j z)) := by
  classical
  by_cases h : 0 < (k:ℝ) ∧ Q.test Z j
  · let G := fun m : Fin k → ℤ => read Q.le Q.mesh Z
      ⟨j,Block.winners Q.mesh (address Q.le) Q.u Q.U (Z j),m,(Q.solver Z j h).r⟩
    have hg : Measurable G := measurable_of_countable _
    simp only [make,dite_eq_left h]
    exact hg.comp ((Q.solver Z j h).measurable.comp
      (show Measurable Q.y from Measurable.of_eval fun _ => measurable_pi_apply _))
  simp only [make,dite_eq_right h];exact measurable_const

def result (j : Fin M) (z : Vec n) :=
  quad Q.A.x (z-Block.frame Q.U (read Q.le Q.mesh Z (Q.make Z j z)))/n

theorem result_measurable (j : Fin M) : Measurable (Q.result Z j) := by
  have hh := Q.make_measurable Z j
  unfold result quad Block.frame
  fun_prop

theorem result_nonneg (j : Fin M) (z : Vec n) : 0 ≤ Q.result Z j z :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Q.A.pos i).le (sq_nonneg _))
    (Nat.cast_nonneg _)

theorem empty (hk : k = 0) (j : Fin M) (z : Vec n) :
    Q.result Z j z ≤ (1+Q.e)*Q.cost z := by
  subst k
  have h : read Q.le Q.mesh Z (Q.make Z j z) = 0 := by ext i;simp [read,Block.word]
  rw [result,h,Plan.frame_zero,sub_zero,cost,Stage.energy,Stage.avg,quad,←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : Q.s * Q.A.x i < Q.e := by
    obtain ⟨(r|r),rfl⟩ := Q.u.surjective i
    · exact Fin.elim0 r
    exact Q.modes.small r
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hp := Q.A.pos i
  have hs := Q.modes.nonneg
  rw [Stage.weight,←mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith

end Last
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## SelectedCost -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Last
open Stage.Pivot
variable {n k l B K M : ℕ} {C : ℝ}
  (Q : Last n k l K) [NeZero B] [NeZero M] (Z : Bank M K B n)

def best := choose (fun j => { _v : Vec n | Q.valid Z j}) (Q.result Z)
def output (z : Vec n) := Q.make Z (Q.best Z z) z

theorem best_measurable : Measurable (Q.best Z) := by
  refine choose_measurable (fun j => ?_) (Q.result_measurable Z)
  by_cases h : Q.valid Z j <;> simp [h]

theorem output_measurable : Measurable (fun z => read Q.le Q.mesh Z (Q.output Z z)) :=
  at_index (g:=fun j z => read Q.le Q.mesh Z (Q.make Z j z)) (Q.best_measurable Z) (Q.make_measurable Z)

omit [NeZero B] [NeZero M] in
theorem nonneg (z : Vec n) : 0 ≤ Q.cost z :=
  div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Schedule.positive Q.A Q.modes.nonneg i).le (sq_nonneg _)) (Nat.cast_nonneg _)

theorem win (h : Q.ready Z) (z : Vec n) :
    Q.valid Z (Q.best Z z) ∧
    Q.result Z (Q.best Z z) z ≤ (1+5*Q.e/2)*Q.cost z + Q.e/32*Q.D := by
  by_cases hk : 0 < (k:ℝ)
  · obtain ⟨j,hj⟩ := h hk
    have ht : Q.test Z j := hj.1
    obtain ⟨hi,hv⟩ := chosen (ok:=fun j => { _v : Vec n | Q.valid Z j})
      (cost:=Q.result Z) z (fun i => Q.result_nonneg Z i z) j (fun _ => ht)
    refine ⟨hi,hv.trans ?_⟩
    rw [result,make,dite_eq_left ⟨hk,ht⟩]
    exact Q.modes.finish hk Q.target Q.budget hj (Q.solver Z j ⟨hk,ht⟩) z
  have hz : k = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (show k ≤ 0 by exact_mod_cast le_of_not_gt hk)
  refine ⟨fun h => (hk h).elim,(Q.empty Z hz _ _).trans ?_⟩
  have he := Q.modes.pos
  have hd := Q.target
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) (Q.nonneg z)) (by positivity)

theorem size (h : Q.ready Z) (z : Vec n) (hb : Budget n Q.e Q.b Q.D C Q.a)
    (hc : 2*Q.cost z ≤ n*C*Q.D) (hr : Q.R ≤ (n:ℝ)^2) :
    (Q.output Z z).size n Q.R := by
  by_cases hk : 0 < (k:ℝ)
  · have ht := (Q.win Z h z).1 hk
    let j := Q.best Z z
    let S := Q.solver Z j ⟨hk,ht⟩
    have hh := Q.modes.params hk Q.target Q.budget
    have hy : len (Q.y z)^2 ≤ (n:ℝ)^2*C*Q.D/(Q.e*Schedule.p Q.A Q.s) := by
      refine (Q.modes.pointwise z).1.trans ?_
      have hp := hh.cost
      have he := hh.eps
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by
        unfold cost at hc; nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n)])
        (by positivity)
    rw [output,make,dite_eq_left ⟨hk,ht⟩]
    exact S.size hh hb (Q.good Z j ht) hy Q.modes.nonneg Q.modes.remain_rate.2
      Q.modes.remain_rate.1 hr
  have hz : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le_of_not_gt hk)
  have hr : 0 ≤ Q.R := by
    have hf := Schedule.monotone Q.A le_rfl Q.modes.nonneg
    rw [show Schedule.f Q.A 0 = 0 by simp [Schedule.f]] at hf
    exact mul_nonneg (Nat.cast_nonneg _) hf
  subst k
  refine ⟨fun i => Fin.elim0 i,?_⟩
  simpa [bitCost] using (div_nonneg hr (show 0 ≤ 2*Real.log 2 by linarith [logtwo]))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Last

/-! ## Tape -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n k l B K M t T D H : ℕ}

namespace Plan

def pad (b : Fin T → Bool) (j : ℕ) := if h : j < T then b ⟨j,h⟩ else false

theorem finite_read (v : ℕ → Bool) (mesh : Bool) (e b L : ℝ) (length t i : ℕ)
    (Z : Fin t → Row n B) (q : Fin t → Token B) (h : i+t ≤ T) :
    reproduce mesh e b L (pad (fun j : Fin T => v j)) length t i Z q =
    reproduce mesh e b L v length t i Z q := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have hh : shift (pad (fun j : Fin T => v j)) (i+1) = shift v (i+1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [pad,show j < T by have := Finset.mem_range.mp hj;omega]
    have ht (w : Token B) : term mesh e b L (pad (fun j : Fin T => v j)) i (Z 0) w =
        term mesh e b L v i (Z 0) w := by
      rcases w with _|(_|⟨j,m⟩) <;> simp [term,amplitude,hh]
    rw [reproduce,reproduce,ht,ih _ _ _ (by unfold next;split <;> omega)]

def uses : Token B → ℕ
  | some (some _) => 1
  | _ => 0

theorem accounting (P : Plan n) (t : ℕ) (s : State n) (Z : Fin t → Row n B) :
    s.1 + (∑ i, uses ((P.run t s Z).2 i)) ≤ (P.run t s Z).1.1 := by
  induction t generalizing s with
  | zero => simp [run]
  | succ t ih =>
    have hx : s.1 + uses (P.emit s.1 s.2 (Z 0)) ≤ ((P.machine B).step (s,Z 0)).1 := by
      change _ ≤ (if s.1 < P.length ∧ P.emit s.1 s.2 (Z 0) ≠ none then s.1+1 else s.1)
      by_cases hl : s.1 < P.length
      · rcases P.emit s.1 s.2 (Z 0) with _|(_|⟨j,m⟩) <;> simp [hl,uses]
      simp [emit,hl,uses]
    rw [run,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,←add_assoc]
    exact (Nat.add_le_add_right hx _).trans (ih _ (fun j => Z j.succ))
end Plan

structure Tape (M t B K D H : ℕ) where
  id : Fin M
  length : ℕ
  changes : Fin t → Bool
  q : Fin t → Plan.Token B
  rank : ℕ
  le : rank ≤ K
  endData : Packet rank D H

abbrev Library (M t n B : ℕ) := Fin M → Fin t → Row n B

def Tape.decode (A : Library M t n B) (Z : Bank H K D n) (mesh : Bool) (e b L : ℝ)
    (w : Tape M t B K D H) : Vec n :=
  Plan.reproduce mesh e b L (Plan.pad w.changes) w.length t 0 (A w.id) w.q +
  read w.le mesh Z w.endData

def Tape.legal (p : Tape M t B K D H) (n e C R : ℝ) :=
  p.length ≤ t ∧ (∀ i, Plan.fits C e (p.q i)) ∧ (∑ i, Plan.uses (p.q i)) ≤ p.length ∧
    p.endData.size n R

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## Chain -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n k l B K M t D H : ℕ}

def lookup (A : Library M t n B) (Z : Bank H K D n) (mesh : Bool) (e b L : ℝ) :
    Option (Tape M t B K D H) → Vec n
  | none => 0
  | some v => Tape.decode A Z mesh e b L v

structure Chain (n k l K : ℕ) where
  P : Plan n
  Q : Last n k l K
  metric : Q.A.x = P.x
  frame : Q.U = P.U
  err : Q.e = P.e
  target : Q.D = P.target
  mesh : Q.mesh = P.mesh
  terminal : Stage.weight Q.A.x Q.s = P.weights P.length

namespace Chain
variable (J : Chain n k l K)

theorem pos : ∀ i, 0 ≤ J.P.weights J.P.length i := by
  rw [←J.terminal]
  exact fun i => (Schedule.positive J.Q.A J.Q.modes.nonneg i).le

theorem spec : ∀ i, 0 ≤ J.P.x i := by rw [←J.metric];exact fun i => (J.Q.A.pos i).le

variable [NeZero M] [NeZero H] [NeZero D]
    (A : Library M t n B) (Z : Bank H K D n) (u F : ℝ)

def index := J.P.firstChoice A u
def z (w : Vec n) := J.P.residual (A (J.index A u w)) w
def tape (w : Vec n) : Tape M t B K D H :=
  ⟨J.index A u w,J.P.length,fun i => J.P.changes i,
    J.P.transcript (A (J.index A u w)) w,k,J.Q.le,J.Q.output Z (J.z A u w)⟩

def error (w : Vec n) := J.Q.result Z (J.Q.best Z (J.z A u w)) (J.z A u w)
def test (w : Vec n) := J.P.atSource w ≤ F ∧
  w ∉ J.P.fails u (A (J.index A u w)) ∧ J.error A Z u w ≤ lossAt J.P.x J.P.U w

def encode (w : Vec n) : Option (Tape M t B K D H) := by
  classical
  exact if J.test A Z u F w then some (J.tape A Z u w) else none

def reconstructed (w : Vec n) :=
  lookup A Z J.P.mesh J.P.e J.P.b J.P.L (J.encode A Z u F w)

def loss (w : Vec n) := lossAt J.P.x J.P.U (w-J.reconstructed A Z u F w)

omit [NeZero H] [NeZero D] in
theorem z_measurable : Measurable (J.z A u) :=
  at_index (g:=fun i => J.P.residual (A i)) (J.P.first_measurable A u)
    (fun i => J.P.residual_measurable (A i))

theorem error_measurable : Measurable (J.error A Z u) :=
  (at_index (J.Q.best_measurable Z) (J.Q.result_measurable Z)).comp (J.z_measurable A u)

theorem measurable_test : MeasurableSet {w | J.test A Z u F w} := by
  have ha : Measurable J.P.atSource := by unfold Plan.atSource Stage.energy Stage.avg Block.frame;fun_prop
  have hb : Measurable (lossAt J.P.x J.P.U) := by unfold lossAt quad Block.frame;fun_prop
  have hc : MeasurableSet {w | w ∉ J.P.fails u (A (J.index A u w))} := by
    let g := fun i => J.P.fails u (A i)
    have hh := at_index (g:=fun i => decideAt (g i)) (J.P.first_measurable A u)
      (fun i => decide_measurable (J.P.fail_measurable u (A i)))
    have hx := (hh (measurableSet_singleton true)).compl
    simpa only [g,index,compl_ofPred,preimage_ofPred_eq,Set.preimage,mem_singleton_iff,at_true] using hx
  exact (measurableSet_le ha measurable_const).inter
    (hc.inter (measurableSet_le (J.error_measurable A Z u) hb))

theorem exact_loss (w : Vec n) :
    lossAt J.P.x J.P.U
      (w-Tape.decode A Z J.P.mesh J.P.e J.P.b J.P.L (J.tape A Z u w)) =
      J.error A Z u w := by
  let v := J.Q.output Z (J.z A u w)
  have he : ∀ x y : Vec n, Block.frame J.P.U (x-y) =
      Block.frame J.P.U x - Block.frame J.P.U y := by
    intro x y;ext i;simp [Block.frame]
  have hh := J.P.reconstruction (A (J.index A u w)) w
  unfold lossAt Tape.decode
  simp only [tape,Plan.finite_read J.P.changes _ _ _ _ _ _ _ _ _ (show 0+t ≤ t by omega)]
  rw [←sub_sub,he,←hh]
  change quad J.P.x (J.z A u w-Block.frame J.P.U (read J.Q.le J.P.mesh Z v))/n = _
  rw [←J.metric,←J.frame,←J.mesh]
  rfl

open scoped Classical in
theorem calculated (w : Vec n) :
    J.loss A Z u F w = {v | J.test A Z u F v}.piecewise (J.error A Z u)
      (lossAt J.P.x J.P.U) w := by
  classical
  by_cases h : J.test A Z u F w
  · simp only [loss,reconstructed,encode,ite_eq_left h,lookup,piecewise,mem_ofPred_eq,J.exact_loss]
  simp [loss,reconstructed,encode,h,lookup,piecewise]

theorem measurable_loss : Measurable (J.loss A Z u F) := by
  classical
  rw [funext (J.calculated A Z u F)]
  exact Measurable.piecewise (J.measurable_test A Z u F) (J.error_measurable A Z u)
    (by unfold lossAt quad Block.frame;fun_prop)

theorem fallback (w : Vec n) : J.loss A Z u F w ≤ lossAt J.P.x J.P.U w := by
  classical
  simp only [J.calculated,piecewise,mem_ofPred_eq]
  split
  next h => exact h.2.2
  exact le_rfl

end Chain
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## Joint -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Chain
open Stage.Pivot
variable {n k l B K M t D H : ℕ} {F u C V : ℝ}
  {J : Chain n k l K}

structure Safe (J : Chain n k l K) (F u C V : ℝ) (t : ℕ) : Prop where
  bound : J.P.Limit C F
  start : 0 < J.P.b
  length : u+J.P.length ≤ t
  positive : 0 < u
  budget : Budget n J.Q.e J.Q.b J.Q.D V J.Q.a
  capacity : 2*(F+J.P.e/(2*(n:ℝ)^2)*J.P.target) ≤ n*V*J.Q.D
  rate : J.Q.R ≤ (n:ℝ)^2

variable [NeZero M] [NeZero H] [NeZero D] {A : Library M t n B} {Z : Bank H K D n}

omit [NeZero H] [NeZero D] in
theorem partial_run {w : Vec n} (h : J.Safe F u C V t) (hw : J.P.atSource w ≤ F)
    (hp : w ∉ J.P.fails u (A (J.index A u w))) :
    J.Q.cost (J.z A u w) ≤ J.P.atSource w + J.P.e/(2*(n:ℝ)^2)*J.P.target ∧
    (∀ i, Plan.fits C J.P.e (J.P.transcript (A (J.index A u w)) w i)) ∧
    (∑ i, Plan.uses (J.P.transcript (A (J.index A u w)) w i)) ≤ J.P.length := by
  have he : 0 < J.P.e := J.err ▸ J.Q.modes.pos
  obtain ⟨hs,hf,hg⟩ := J.P.succeeds h.bound he h.start _ w hw h.length hp
  refine ⟨?_,hf,?_⟩
  · rw [Last.cost,J.terminal];exact hg
  have ht := J.P.accounting t (J.P.startAt w) (A (J.index A u w))
  rw [hs] at ht
  exact (Nat.le_add_left _ _).trans ht

theorem legal (h : J.Safe F u C V t) (hr : J.Q.ready Z) {w : Vec n}
    {p : Tape M t B K D H} (hv : J.encode A Z u F w = some p) :
    p.legal n J.P.e C J.Q.R ∧ p.length = J.P.length ∧ p.rank = k := by
  classical
  unfold encode at hv
  split at hv
  next ht =>
    have hh := ht.1
    obtain ⟨hg,hf,hs⟩ := partial_run h hh ht.2.1
    rw [←Option.some.inj hv]
    have hl : J.P.length ≤ t := by exact_mod_cast (show (J.P.length:ℝ) ≤ t by linarith [h.positive,h.length])
    refine ⟨⟨hl,hf,hs,J.Q.size Z hr _ h.budget ?_ h.rate⟩,rfl,rfl⟩
    linarith [h.capacity]
  contradiction

theorem error_bound (h : J.Safe F u C V t) (hr : J.Q.ready Z)
    (w : Vec n) (hw : J.P.atSource w ≤ F)
    (hp : w ∉ J.P.fails u (A (J.index A u w))) :
    J.error A Z u w ≤ (1+5*J.P.e/2)*J.P.atSource w + J.P.e/8*J.P.target := by
  have ha := (partial_run h hw hp).1
  have hv := (J.Q.win Z hr (J.z A u w)).2
  rw [J.err,J.target] at hv
  have he : 0 < J.P.e := J.err ▸ J.Q.modes.pos
  have hu : J.P.e ≤ 1/20 := J.err ▸ J.Q.modes.tiny
  have hd : 0 < J.P.target := J.P.Dpos
  have hn : 768 ≤ (n:ℝ) := h.budget.dim
  have hn' : 0 < (n:ℝ) := by linarith
  have hx : (1+5*J.P.e/2)/(2*(n:ℝ)^2) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine hv.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ha (by positivity)) _).trans ?_)
  have hj := mul_le_mul_of_nonneg_right hx (show 0 ≤ J.P.e*J.P.target by positivity)
  rw [show (1+5*J.P.e/2)/(2*(n:ℝ)^2)*(J.P.e*J.P.target) =
    (1+5*J.P.e/2)*(J.P.e/(2*(n:ℝ)^2)*J.P.target) by ring] at hj
  linarith [show 0 ≤ J.P.e*J.P.target by positivity]

theorem effective (h : J.Safe F u C V t) (hr : J.Q.ready Z) (i : Fin M) :
    Effective J.P (A i) F u (J.loss A Z u F) := by
  classical
  refine ⟨J.measurable_loss A Z u F,fun w => nonneg_loss J.spec _ _,fun w _ =>
    J.fallback A Z u F w,fun w hw => ?_⟩
  obtain ⟨hf,hs⟩ := not_or.mp (show ¬(F < J.P.atSource w ∨ w ∈ J.P.fails u (A i)) from hw)
  have hp := J.P.first_valid A u J.pos w i hs
  refine le_trans ?_ (error_bound h hr w (le_of_not_gt hf) hp)
  simp only [J.calculated,piecewise,mem_ofPred_eq]
  split
  · exact le_rfl
  next hh => exact le_of_not_ge fun hx => hh ⟨le_of_not_gt hf,hp,hx⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Chain

/-! ## Prefix -/

/-! ## Prefix -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot
variable {n t d N : ℕ} {α : Type}
abbrev Bits := List Bool

def Prefix (p : α → Prop) (send : α → Bits) :=
  ∀ {x y : α} {a b : Bits}, p x → p y → send x ++ a = send y ++ b → x=y ∧ a=b

def bits (d v : ℕ) := List.ofFn fun i : Fin d => v.testBit i
@[simp] theorem bits_length (v d : ℕ) : (bits d v).length = d := by simp [bits]

theorem bits_prefix (d : ℕ) : Prefix (fun v : ℕ => v < 2^d) (bits d) := by
  intro x y a b hx hy h
  obtain ⟨he,ht⟩ := List.append_inj h (by simp)
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_,ht⟩
  by_cases hi : i < d
  · have hh := congrArg (fun l : Bits => l[i]?) he
    simpa [bits,hi] using hh
  have hp : (2:ℕ)^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_eq_false_of_lt (hx.trans_le hp),Nat.testBit_eq_false_of_lt (hy.trans_le hp)]

theorem fits_nat (v N : ℕ) (h : v ≤ N) : v < 2^Stage.Pivot.width N := by
  have hh := (width_bound (Nat.cast_nonneg (α:=ℝ) N)).1
  exact_mod_cast (show (v:ℝ) < 2^Stage.Pivot.width N from
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le h) hh)

def idx (x : Fin N) := bits (Stage.Pivot.width N) x

theorem idx_prefix {x y : Fin N} {a b : Bits} (h : idx x ++ a = idx y ++ b) :
    x=y ∧ a=b := by
  obtain ⟨he,ht⟩ := bits_prefix _ (fits_nat x N x.isLt.le) (fits_nat y N y.isLt.le) h
  exact ⟨Fin.ext he,ht⟩

def signed (d : ℕ) (x : ℤ) := decide (x < 0) :: bits d x.natAbs

theorem signed_prefix (d : ℕ) :
    Prefix (fun x : ℤ => |(x:ℝ)| < 2^d) (signed d) := by
  intro x y a b hx hy h
  simp only [signed,List.cons_append,List.cons.injEq] at h
  have hv (x : ℤ) (h : |(x:ℝ)| < 2^d) : x.natAbs < 2^d := by
    exact_mod_cast (show (x.natAbs:ℝ) < 2^d by simpa using h)
  obtain ⟨he,ht⟩ := bits_prefix _ (hv x hx) (hv y hy) h.2
  refine ⟨?_,ht⟩
  have hh : x < 0 ↔ y < 0 := by simpa using congrArg (fun b => b=true) h.1
  omega

def serial (send : α → Bits) : {m : ℕ} → (Fin m → α) → Bits
  | 0, _ => []
  | _+1, x => send (x 0) ++ serial send (fun j => x j.succ)

theorem serial_length (send : α → Bits) (x : Fin n → α) :
    (serial send x).length = ∑ i, (send (x i)).length := by
  induction n with
  | zero => simp [serial]
  | succ n ih =>
    rw [serial,List.length_append,ih,Fin.sum_univ_succ]

theorem serial_prefix {p : α → Prop} {send : α → Bits} (h : Prefix p send) (n : ℕ) :
    Prefix (fun x : Fin n → α => ∀ i, p (x i)) (serial send) := by
  induction n with
  | zero =>
    intro x y a b _ _ he
    exact ⟨Subsingleton.elim _ _,he⟩
  | succ n ih =>
    intro x y a b hx hy he
    rw [serial,serial,List.append_assoc,List.append_assoc] at he
    obtain ⟨h₁,h₂⟩ := h (hx 0) (hy 0) he
    obtain ⟨h₃,h₄⟩ := ih (fun i => hx i.succ) (fun i => hy i.succ) h₂
    refine ⟨?_,h₄⟩
    funext i
    exact Fin.cases h₁ (fun j => congrFun h₃ j) i

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## Wire -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot
variable {n k t B M K D H : ℕ} {C e R W : ℝ}

def cap (C e : ℝ) := ⌊Real.log C/(2*Real.log (1+e/10))⌋₊

def symbol (C e : ℝ) : Plan.Token B → Bits
  | none => [false,false]
  | some none => [false,true]
  | some (some (i,q)) => true :: true :: (idx i ++ bits (Stage.Pivot.width (cap C e)) q)

theorem symbol_prefix : Prefix (Plan.fits (B:=B) C e) (symbol C e) := by
  intro x y a b hx hy h
  rcases x with _|(_|⟨i,q⟩) <;> rcases y with _|(_|⟨j,r⟩) <;>
    simp [symbol] at h ⊢ <;> try assumption
  obtain ⟨rfl,hh⟩ := idx_prefix h
  obtain ⟨rfl,ht⟩ := bits_prefix _ (fits_nat q (cap C e) hx) (fits_nat r (cap C e) hy) hh
  simp [ht]

theorem symbol_length (x : Fin t → Plan.Token B) :
    (serial (symbol C e) x).length ≤
      t*(2+Stage.Pivot.width (cap C e)) + (∑ i, Plan.uses (x i))*Stage.Pivot.width B := by
  rw [serial_length,Finset.sum_mul,show t*(2+Stage.Pivot.width (cap C e)) =
    ∑ _ : Fin t, (2+Stage.Pivot.width (cap C e)) by simp,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases x i with _|(_|⟨j,q⟩) <;> simp [symbol,idx,Plan.uses]; omega

def ok (W : ℝ) (x : Fin D × ℤ × ℤ) :=
  |(x.2.2:ℝ)| < 2^Stage.Pivot.width (4*W) ∧
    (payload x.2.1:ℝ) < 2^Stage.Pivot.width (4*W) ∧
    |(x.2.1:ℝ)| < 2^payload x.2.1

def cell (W : ℝ) (x : Fin D × ℤ × ℤ) : Bits :=
  idx x.1 ++ (signed (Stage.Pivot.width (4*W)) x.2.2 ++
    (bits (Stage.Pivot.width (4*W)) (payload x.2.1) ++ signed (payload x.2.1) x.2.1))

theorem cell_prefix : Prefix (ok (D:=D) W) (cell W) := by
  rintro ⟨i,m,r⟩ ⟨j,m',r'⟩ a b hx hy h
  change |(r:ℝ)| < 2^Stage.Pivot.width (4*W) ∧
    (payload m:ℝ) < 2^Stage.Pivot.width (4*W) ∧ |(m:ℝ)| < 2^payload m at hx
  change |(r':ℝ)| < 2^Stage.Pivot.width (4*W) ∧
    (payload m':ℝ) < 2^Stage.Pivot.width (4*W) ∧ |(m':ℝ)| < 2^payload m' at hy
  simp only [cell,List.append_assoc] at h
  obtain ⟨rfl,hA⟩ := idx_prefix h
  obtain ⟨rfl,hB⟩ := signed_prefix _ hx.1 hy.1 hA
  obtain ⟨hh,h⟩ := bits_prefix _ (by exact_mod_cast hx.2.1 : payload m < 2^Stage.Pivot.width (4*W))
    (by exact_mod_cast hy.2.1 : payload m' < 2^Stage.Pivot.width (4*W)) hB
  have hv := hy.2.2
  rw [← hh] at h hv
  obtain ⟨rfl,ht⟩ := signed_prefix _ hx.2.2 hv h
  exact ⟨rfl,ht⟩

def fields (x : Packet k D H) := fun i => (x.q i,x.m i,x.r i)
def packet (n : ℝ) (x : Packet k D H) := idx x.id ++ serial (cell (n^2)) (fields x)

theorem packet_length (n : ℝ) (x : Packet k D H) :
    (packet n x).length = Stage.Pivot.width H + (k*Stage.Pivot.width D + bitCost (n^2) x.m) := by
  rw [packet,List.length_append,serial_length,idx,bits_length]
  unfold bitCost
  rw [show k*Stage.Pivot.width D = ∑ _ : Fin k, Stage.Pivot.width D by simp,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [cell,fields,idx,signed]
  omega

theorem packet_prefix (d : ℝ) {x y : Packet k D H} {a b : Bits} {R S : ℝ}
    (hx : x.size d R) (hy : y.size d S)
    (h : packet d x ++ a = packet d y ++ b) : x=y ∧ a=b := by
  rw [packet,packet,List.append_assoc,List.append_assoc] at h
  obtain ⟨hi,hh⟩ := idx_prefix h
  obtain ⟨he,ht⟩ := serial_prefix (cell_prefix (W:=d^2)) k
    (x:=fields x) (y:=fields y) hx.1 hy.1 hh
  refine ⟨?_,ht⟩
  cases x;cases y
  simp only [fields,funext_iff,Prod.mk.injEq] at he
  congr 1
  · exact funext fun i => (he i).1
  · exact funext fun i => (he i).2.1
  exact funext fun i => (he i).2.2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## WireCount -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot
variable {n t B M K D H N : ℕ} {C e R W : ℝ}

abbrev Msg (M t B K D H : ℕ) := Option (Tape M t B K D H)

def send (n C e : ℝ) : Msg M t B K D H → Bits
  | none => [false]
  | some p => true :: (idx p.id ++
    (bits (Stage.Pivot.width t) p.length ++
    (bits (Stage.Pivot.width K) p.rank ++
    (List.ofFn p.changes ++
    (serial (symbol C e) p.q ++ packet n p.endData)))))

def valid (n C e : ℝ) : Msg M t B K D H → Prop
  | none => True
  | some p => ∃ R, p.legal n e C R

theorem send_prefix (d : ℝ) : Prefix (valid (M:=M) (t:=t) (B:=B) (K:=K) (D:=D) (H:=H) d C e)
    (send d C e) := by
  intro x y a b hx hy h
  cases x with
  | none =>
    cases y with
    | none => exact ⟨rfl,(List.cons.inj h).2⟩
    | some y => simp [send] at h
  | some x =>
    cases y with
    | none => simp [send] at h
    | some y =>
      obtain ⟨i,r,s,q,k,hk,u⟩ := x
      obtain ⟨j,r',s',q',k',hk',u'⟩ := y
      obtain ⟨R,h₁,h₂,_,h₃⟩ := hx
      obtain ⟨S,g₁,g₂,_,g₃⟩ := hy
      simp only [send,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
      obtain ⟨rfl,hA⟩ := idx_prefix h
      obtain ⟨rfl,hB⟩ := bits_prefix _ (fits_nat r t h₁) (fits_nat r' t g₁) hA
      obtain ⟨rfl,hC⟩ := bits_prefix _ (fits_nat k K hk) (fits_nat k' K hk') hB
      obtain ⟨hs,h⟩ := List.append_inj hC (by simp)
      have hv : s=s' := by
        ext i
        have hh := congrArg (fun l : Bits => l[i.val]?) hs
        simpa [i.isLt] using hh
      obtain ⟨he,h⟩ := serial_prefix symbol_prefix t (x:=q) (y:=q') h₂ g₂ h
      obtain ⟨hu,ht⟩ := packet_prefix d (x:=u) (y:=u') h₃ g₃ h
      subst s' q' u'
      exact ⟨rfl,ht⟩

def padded (N : ℕ) (l : Bits) := l ++ List.replicate (N-l.length) false
def vector (N : ℕ) (l : Bits) (h : l.length ≤ N) : Fin N → Bool :=
  fun i => (padded N l)[i.val]'(by simp [padded,Nat.add_sub_of_le h,i.isLt])

theorem back (N : ℕ) (l : Bits) (h : l.length ≤ N) :
    List.ofFn (vector N l h) = padded N l := by
  apply List.ext_getElem
  · simp [padded,Nat.add_sub_of_le h]
  intro i hi hi'
  simp [vector]

/-- The cardinality argument groups physical words by a padded prefix.
The numerical decoder itself reads the parsed fields of a tape. -/
theorem codebook (A : Library M t n B) (Z : Bank H K D n) (mesh : Bool)
    (e b L C : ℝ) (N : ℕ) :
    ∃ S : Finset (Vec n), S.card ≤ 2^N ∧
      ∀ x : Msg M t B K D H, valid n C e x → (send n C e x).length ≤ N →
        lookup A Z mesh e b L x ∈ S := by
  classical
  let X := {x : Msg M t B K D H // valid n C e x ∧ (send n C e x).length ≤ N}
  let f := fun x : X => vector N (send n C e x.1) x.2.2
  have h : Function.Injective f := by
    intro x y he
    have hh := congrArg List.ofFn he
    change List.ofFn (vector N _ _) = List.ofFn (vector N _ _) at hh
    rw [back,back] at hh
    exact Subtype.ext ((send_prefix n) x.2.1 y.2.1 hh).1
  let := Fintype.ofInjective f h
  let z := fun x : X => lookup A Z mesh e b L x.1
  refine ⟨Finset.univ.image z,Finset.card_image_le.trans ?_,fun x hx hw =>
    Finset.mem_image.mpr ⟨⟨x,hx,hw⟩,Finset.mem_univ _,rfl⟩⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f h

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## Header -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot Sections
variable {n t B M K D H : ℕ} {C e R L X : ℝ}

def bitsFor (m : ℕ) : ℝ := Stage.Pivot.width m

def header (n M t K D H : ℕ) (C e : ℝ) :=
  1+bitsFor M+bitsFor t+bitsFor K+bitsFor H +
    t*(6+bitsFor (cap C e)) + K*(bitsFor D+30*Real.log n)

theorem bits_bound (m : ℕ) (hm : 1 ≤ (m:ℝ)) :
    bitsFor m ≤ Real.log m/Real.log 2+3 := by
  have hp : 0 < (m:ℝ) := by linarith
  have h₂ : 0 < Real.log 2 := by linarith [logtwo]
  have h := Real.log_le_log (by positivity : 0 < (m:ℝ)+1)
    (show (m:ℝ)+1 ≤ m*2 by linarith)
  rw [Real.log_mul hp.ne' (by norm_num)] at h
  refine (width_bound hp.le).2.trans ?_
  field_simp;linarith

theorem serialized (hn : 1 ≤ (n:ℝ)) (hB : 1 ≤ (B:ℝ)) (p : Tape M t B K D H)
    (h : p.legal n e C R) :
    ((send n C e (some p)).length:ℝ) ≤ header n M t K D H C e +
      p.length*Real.log B/Real.log 2 + R/(2*Real.log 2) := by
  have h₁ : ((serial (symbol C e) p.q).length:ℝ) ≤
      t*(2+bitsFor (cap C e)) + p.length*bitsFor B := by
    have hh := (symbol_length (C:=C) (e:=e) p.q).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ h.2.2.1) _)
    unfold bitsFor;exact_mod_cast hh
  have h₂ : (p.rank:ℝ)*(bitsFor D+30*Real.log n) ≤ K*(bitsFor D+30*Real.log n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast p.le)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hn)))
  have h₃ := mul_le_mul_of_nonneg_left (bits_bound B hB) (Nat.cast_nonneg (α:=ℝ) p.length)
  rw [mul_add,←mul_div_assoc] at h₃
  have h₄ : (p.length:ℝ) ≤ t := by exact_mod_cast h.1
  have h₅ := h.2.2.2.2
  simp only [send,idx,List.length_cons,List.length_append,List.length_ofFn,bits_length,packet_length]
  push_cast
  unfold header
  unfold bitsFor at *
  linarith

theorem bounded_width {m : ℕ} (hn : 1 ≤ (n:ℝ)) (hl : 1 ≤ Real.log n)
    (hm : (m:ℝ) ≤ (n:ℝ)^5) : bitsFor m ≤ 15*Real.log n := by
  have hp : 0 < (n:ℝ) := by linarith
  by_cases h : m=0
  · simp [h,bitsFor,Stage.Pivot.width];linarith
  have ht : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hh := Real.log_le_log (by linarith : 0 < (m:ℝ)) hm
  rw [Real.log_pow] at hh
  norm_num at hh
  refine (bits_bound _ ht).trans ?_
  rw [←le_sub_iff_add_le,div_le_iff₀ (by linarith [logtwo])]
  nlinarith [logtwo]

theorem pool_bound (h : Sized L e X n) :
    (pool L e n:ℝ)*root n^2 ≤ (4*L+5)*n := by
  have ht := h.t
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have he := h.pos
  have hs := h.small
  have hr : 0 < root n := by linarith
  have hv : root n^2 ≤ (n:ℝ) := by
    have hz := Real.log_le_sub_one_of_pos hp
    rw [← (Sections.identities hn).2.2] at hz
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ root n^2 by nlinarith) (sq_nonneg (root n))]
  have hd : root n^2/(2*n) ≤ step e n := by
    have h₁ := (scales hn ht).1
    unfold step;field_simp
    nlinarith [h₁.1,mul_le_mul_of_nonneg_right hs (by nlinarith [h₁.1] : 0 ≤ Real.log (Sections.first n))]
  have hd' := (show 0 < root n^2/(2*n) by positivity).trans_le hd
  have hy := Nat.ceil_lt_add_one (div_nonneg h.Lpos.le hd'.le)
  have hx : ((steps L e n:ℝ)-2)*step e n ≤ L := by
    rw [←le_div_iff₀ hd'];unfold steps;push_cast;linarith
  have hw : (steps L e n:ℝ)*root n^2 ≤ 2*L*n+2*root n^2 := by
    have hL := h.Lpos
    have hz : 0 ≤ (steps L e n:ℝ)-2 := by
      have ht' : 0 < ⌈L/step e n⌉₊ := Nat.ceil_pos.mpr (div_pos hL hd')
      have h₀ : 1 ≤ (⌈L/step e n⌉₊:ℝ) := by exact_mod_cast ht'
      unfold steps;push_cast;linarith
    have hh := (mul_le_mul_of_nonneg_left hd hz).trans hx
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    linarith
  have hz : (pad L e n:ℝ) ≤ steps L e n + (1:ℝ) :=
    (Nat.ceil_lt_add_one (show 0 ≤ e*steps L e n by positivity)).le.trans
      (add_le_add_left (mul_le_of_le_one_left (by positivity) (by linarith)) _)
  unfold pool;push_cast
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg (root n))]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## Sublinear -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot Sections
variable {n t M K D H : ℕ} {C e R L X γ A : ℝ}

theorem cap_width (he : 0 < e) (ha : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ C : ℝ, 1 ≤ C → C ≤ A*(n:ℝ)^4 →
      bitsFor (cap C e) ≤ 12*root n := by
  let d := 2*Real.log (1+e/10)
  let b := (Real.log A+4)/d
  have hp : 0 < A := by linarith
  have hd : 0 < d := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hb : 0 < b := div_pos (by linarith [Real.log_nonneg ha]) hd
  filter_upwards [large 1,root_limit.eventually (eventually_ge_atTop 2),
    root_limit.eventually (eventually_ge_atTop (Real.log (b+1)))] with n hn ht hn'
  have hh : 0 < (n:ℝ) := by linarith
  have hr : 0 < root n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [←(Sections.identities hn).2.2];exact one_le_pow₀ (by linarith)
  intro C hc hx
  have hc' : 0 < C := by linarith
  have hm : (cap C e:ℝ) ≤ b*Real.log n := by
    refine (Nat.floor_le (div_nonneg (Real.log_nonneg hc) hd.le)).trans ?_
    have h := Real.log_le_log hc' hx
    rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at h
    norm_num at h
    rw [show b=(Real.log A+4)/d from rfl,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_nonneg ha]) hd.le
  have hq : Real.log ((cap C e:ℝ)+1) ≤ 5*root n := by
    have hw := Real.log_le_log (by positivity : 0 < (cap C e:ℝ)+1)
      (show (cap C e:ℝ)+1 ≤ (b+1)*root n^4 by rw [(Sections.identities hn).2.2]; linarith)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hw
    norm_num at hw
    linarith [Real.log_le_sub_one_of_pos hr]
  refine (width_bound (Nat.cast_nonneg (α:=ℝ) (cap C e))).2.trans ?_
  rw [←le_sub_iff_add_le,div_le_iff₀ (by linarith [logtwo])]
  nlinarith [logtwo]

theorem header_raw (h : Sized L e X n)
    (hm : (M:ℝ) ≤ (n:ℝ)^5) (hh : (H:ℝ) ≤ (n:ℝ)^5)
    (ht : (pool L e n:ℝ) ≤ (n:ℝ)^5)
    (hc : bitsFor (cap C e) ≤ 12*root n) :
    header n M (pool L e n) (Sections.count e n) (last n) H C e ≤
      110*(Real.log n)^2+18*(4*L+5)*n/root n := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hu := h.t
  have hp : 0 < root n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [←(Sections.identities hn).2.2];exact one_le_pow₀ (by linarith)
  have hw := le_self_pow₀ hn (by decide : 5 ≠ 0)
  have h₁ := bounded_width hn hl hm
  have h₂ := bounded_width hn hl ht
  have h₃ := bounded_width hn hl (h.tiny.trans hw)
  have h₄ := bounded_width hn hl hh
  have h₅ := bounded_width hn hl (h.small₂.trans hw)
  have hk : (Sections.count e n:ℝ) ≤ Real.log n := by
    have hx := Real.log_le_log (by unfold last;positivity : 0 < (last n:ℝ)) h.small₂
    linarith [h.schur',h.large]
  have ha : (pool L e n:ℝ)*(6+bitsFor (cap C e)) ≤ 18*(4*L+5)*n/root n := by
    rw [le_div_iff₀ hp]
    have hz := mul_le_mul_of_nonneg_left (show 6+bitsFor (cap C e) ≤ 18*root n by linarith)
      (Nat.cast_nonneg (α:=ℝ) (pool L e n))
    nlinarith [pool_bound h,mul_le_mul_of_nonneg_right hz hp.le]
  have hb : (Sections.count e n:ℝ)*(bitsFor (last n)+30*Real.log n) ≤
      Real.log n*(15*Real.log n+30*Real.log n) :=
    mul_le_mul hk (by linarith) (add_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  unfold header
  nlinarith

theorem header_small (hL : 0 < L) (he : 0 < e) (ha : 1 ≤ A) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ {M H : ℕ} {C X : ℝ}, Sized L e X n →
      (M:ℝ) ≤ (n:ℝ)^5 → (H:ℝ) ≤ (n:ℝ)^5 → 1 ≤ C → C ≤ A*(n:ℝ)^4 →
      header n M (pool L e n) (Sections.count e n) (last n) H C e ≤ γ*n := by
  filter_upwards [cap_width he ha,subpoly (220/γ) 2 (by norm_num : (0:ℝ)<1),
    root_limit.eventually (eventually_ge_atTop (36*(4*L+5)/γ)),large (4*L+5)]
    with n hc hd hr hb
  intro M H C X h hm hh ht hu
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hw := h.t
  have hp : 0 < root n := by linarith
  have hv : (pool L e n:ℝ) ≤ (n:ℝ)^5 := by
    refine le_trans ?_ (pow_le_pow_right₀ hn (by decide : 2 ≤ 5))
    calc
      _ ≤ (pool L e n:ℝ)*root n^2 := le_mul_of_one_le_right
        (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
      _ ≤ _ := (pool_bound h).trans (by nlinarith)
  refine (header_raw h hm hh hv (hc C ht hu)).trans ?_
  have h₁ : 110*(Real.log n)^2 ≤ γ*n/2 := by
    rw [Real.rpow_one] at hd
    have hl : 1 ≤ (last n:ℝ) := by
      unfold last;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
    have hh' := (le_mul_of_one_le_right (by positivity : 0 ≤ 220/γ*(Real.log n)^2) hl).trans hd
    rw [div_mul_eq_mul_div,div_le_iff₀ hg] at hh'
    linarith
  have h₂ : 18*(4*L+5)*n/root n ≤ γ*n/2 := by
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ hg] at hr
    nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) n)]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## Length -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream
open Stage.Pivot Sections
variable {n t M K D H m : ℕ} {C e R L X A b : ℝ}

def Charged (L e b n R : ℝ) (m : ℕ) :=
  0 ≤ R ∧ R+((m:ℝ)-1)*(1-1/n)*(2*(1-8*e))*b ≤ n*L+1

theorem rate_budget (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {R X : ℝ}, Sized L e X n →
      m ≤ pool L e n → Charged L e (Real.log (Sections.first n)) n R m →
      m*Real.log (Sections.first n)/Real.log 2 + R/(2*Real.log 2) ≤
        n*(L/(2*(1-8*e)*Real.log 2)+e/2) := by
  filter_upwards [subpoly (32/e) 1 (by norm_num : (0:ℝ)<1),large (16*(1+4*(4*L+5))/e)]
    with n h₁ h₂
  intro m R X h hm hp
  let b := Real.log (Sections.first n)
  let d := 2*(1-8*e)
  have hd : 1 ≤ d := by unfold d;linarith
  have hd' : d ≤ 2 := by unfold d;linarith
  have hh : 0 < d := by linarith
  have ht := h.t
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hn' : 0 < (n:ℝ) := by linarith
  have hb : 0 ≤ b := by unfold b;nlinarith [(scales hn ht).1.1]
  have hw : (m:ℝ)*b ≤ 2*(4*L+5)*n := by
    have hh := mul_le_mul (show (m:ℝ) ≤ pool L e n by exact_mod_cast hm)
      (scales hn ht).1.2 hb (Nat.cast_nonneg _)
    unfold b;linarith [pool_bound h]
  have hl : b ≤ e*n/32 := by
    rw [Real.rpow_one,pow_one] at h₁
    have hm : 1 ≤ (last n:ℝ) := by
      unfold last;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
    have hx := (le_mul_of_one_le_right
      (show 0 ≤ 32/e*Real.log n from mul_nonneg (by positivity) (Real.log_nonneg hn)) hm).trans h₁
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hx
    have hz := Real.log_le_log (by unfold Sections.first;positivity : 0 < (Sections.first n:ℝ)) h.small₁
    unfold b;linarith
  have hs : (m:ℝ)*b*d + R*d/2 ≤ n*L + (n:ℝ)*e*d*Real.log 2/2 := by
    have hx : ((m:ℝ)-1)*(1-1/(n:ℝ))*d*b = m*b*d-b*d-((m:ℝ)-1)*b*d/n := by ring
    obtain ⟨hr,hc⟩ := hp
    change R+((m:ℝ)-1)*(1-1/(n:ℝ))*d*b ≤ n*L+1 at hc
    rw [hx] at hc
    have hy : ((m:ℝ)-1)*b*d/n ≤ 4*(4*L+5) := by
      rw [div_le_iff₀ hn']
      nlinarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (m:ℝ)*b by positivity)]
    rw [div_le_iff₀ he] at h₂
    have hz := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ d*Real.log 2 by nlinarith [logtwo]) (show 0 ≤ (n:ℝ)*e by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hd' hr]
  have hlog : 0 < Real.log 2 := by linarith [logtwo]
  change m*b/Real.log 2+R/(2*Real.log 2) ≤ n*(L/(d*Real.log 2)+e/2)
  field_simp
  linarith

theorem bit_budget (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20) (ha : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ {M H : ℕ} {C X R : ℝ},
      Sized L e X n → (M:ℝ) ≤ (n:ℝ)^5 → (H:ℝ) ≤ (n:ℝ)^5 →
      1 ≤ C → C ≤ A*(n:ℝ)^4 →
      ∀ p : Tape M (pool L e n) (Sections.first n) (Sections.count e n) (last n) H,
      p.legal n e C R → Charged L e (Real.log (Sections.first n)) n R p.length →
      ((send n C e (some p)).length:ℝ) ≤ n*(L/(2*(1-8*e)*Real.log 2)+e) := by
  filter_upwards [rate_budget hL he hu,header_small hL he ha (half_pos he)] with n hv hw
  intro M H C X R h hm hh hc hc' p hp hr
  have hb : 1 ≤ (Sections.first n:ℝ) := by
    unfold Sections.first;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  refine (serialized (by linarith [h.dim] : 1 ≤ (n:ℝ)) hb p hp).trans ?_
  linarith [hv h hp.1 hr,hw h hm hh hc hc']

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Stream

/-! ## Calibrate -/

/-! ## Calibrate -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
open Encode Sections
variable {n k l N : ℕ} {A : Data n} {U : Rotation n} {e L X δ : ℝ} {mesh : Bool}

structure Input (n : ℕ) (δ : ℝ) where
  A : Data n
  U : Rotation n
  sorted : Antitone A.x
  floor : ∀ i, δ/2 ≤ A.x i
  tr : (n:ℝ)/2 ≤ ∑ i, A.x i
  pos : 0 < δ

def tol (e : ℝ) (n : ℕ) := e/(32*(n:ℝ)^2)

structure Runs (I : Input n δ) (L e : ℝ) (N : ℕ) (mesh : Bool)
    (J : Chain n k l (Sections.count e n)) : Prop where
  data : J.Q.A = I.A
  rotation : J.P.U = I.U
  eps : J.P.e = e
  first : J.P.b = Real.log (Sections.first n)
  second : J.Q.b = Real.log (last n)
  goal : J.P.L = L
  scan : J.P.N = N
  grid : J.P.mesh = mesh
  len : J.P.length ≤ steps L e n
  initial : J.P.s 0 = start I.A L δ (tol e n)
  final : J.Q.s = J.P.s J.P.length
  knots : ∃ W : Partition I.A, W.s = start I.A L δ (tol e n) ∧
    W.t = cut I.A W.s (Sections.rank e n) ∧ W.e = e ∧ W.b = Real.log (Sections.first n) ∧
    J.P.s = W.knots ∧ J.Q.s = W.t ∧ (∀ i, i < J.P.length → W.t < J.P.s i)
  active : StrictMono (fun i => J.Q.u (.inl i))
  inactive : StrictMono (fun j => J.Q.u (.inr j))
  split : 0 < (k:ℝ) →
    (∑ j, J.Q.A.x (J.Q.u (.inr j))) ≤ 2*p J.Q.A J.Q.s*Sections.rank e n
  progress : ∀ i, i < J.P.length → i+1 < J.P.length →
    (1-1/(n:ℝ))*step e n ≤ f I.A (J.P.s i)-f I.A (J.P.s (i+1))

structure Large (L e X : ℝ) (n : ℕ) : Prop extends Sized L e X n where
  first : 4*(L+1) ≤ Real.log (Sections.first n)
  big : L+1 ≤ n
  total_lower : 1 ≤ n*L

theorem sufficient (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Large L e (Sections.mass η n) n ∧ Large L e (zeroMass L n) n := by
  filter_upwards [eventually_sized hL he hu hη hη',Test.first_limit.eventually
    (eventually_ge_atTop (4*(L+1))),large (L+1),large (1/L)] with n hh hf hg hr
  rw [div_le_iff₀ hL] at hr
  exact ⟨⟨hh.1,hf,hg,hr⟩,⟨hh.2,hf,hg,hr⟩⟩

theorem Large.tolerance (h : Large L e X n) :
    0 < tol e n ∧ tol e n ≤ 1/(n:ℝ) ∧
      L+tol e n ≤ steps L e n*((1-1/(n:ℝ))*step e n) := by
  have he := h.pos
  have hs := h.small
  have hn : 2 ≤ (n:ℝ) := h.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hb := h.first
  have hL := h.Lpos
  have hz : 0 < Real.log (Sections.first n) := by linarith
  have h₁ : 0 < step e n := by
    unfold step
    have : 0 < 1-8*e := by linarith
    positivity
  have h₂ : tol e n ≤ 1/(n:ℝ) := by unfold tol;field_simp;nlinarith
  refine ⟨by unfold tol;positivity,h₂,?_⟩
  have hh : L+step e n ≤ (steps L e n:ℝ)*step e n := by
    have hw := (div_le_iff₀ h₁).mp (Nat.le_ceil (L/step e n))
    unfold steps;push_cast;linarith
  refine (add_le_add_right h₂ _).trans ?_
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by field_simp;linarith))
  rw [step]
  field_simp
  have hh' : L+1 ≤ (1-8*e)*Real.log (Sections.first n) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh' hp.le, mul_le_mul_of_nonneg_left hn
    (show 0 ≤ (1-8*e)*Real.log (Sections.first n) by linarith)]

theorem construct (h : Large L e X n) (I : Input n δ) (N : ℕ) (mesh : Bool) :
    ∃ k l, ∃ J : Chain n k l (Sections.count e n), Runs I L e N mesh J := by
  let b := Real.log (Sections.first n)
  let s := start I.A L δ (tol e n)
  let K : ℝ := Sections.rank e n
  obtain ⟨hs,_,_,hz⟩ := starts I.A h.Lpos I.pos h.tolerance.1 I.floor
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cuts I.A (K:=K) hs.le
  have hb : 0 < b := by unfold b;linarith [h.Lpos,h.first]
  let W : Partition I.A := ⟨s,cut I.A s K,e,b,h₁,h₂,h.dim,h.pos,h.small,hb,
    fun ht => (Nat.le_ceil _).trans (h₃ ht)⟩
  obtain ⟨P,hx,hr,he,hb',hl,hn,hm,ht,hi,hf,hkn,hstrict,hp⟩ := W.assemble L h.Lpos I.U mesh N
    (steps L e n) (hz.trans h.tolerance.2.2)
  obtain ⟨k,l,u,hu,hleft,hright⟩ := split_axes (A:=I.A) h₁ h.pos h.small I.sorted
  have hc (hk : 0 < (k:ℝ)) := hu.counts hk h.ranklow (h₄ (hu.active hk))
  have hw : k ≤ Sections.count e n := by
    by_cases hk : 0 < k
    · exact Nat.le_floor (hc (by exact_mod_cast hk)).1
    omega
  let Q : Encode.Last n k l (Sections.count e n) := ⟨I.A,I.U,W.t,e,P.target,
    Real.log (last n),mesh,hw,u,hu,P.Dpos,by linarith [h.large]⟩
  let J : Chain n k l (Sections.count e n) :=
    ⟨P,Q,hx.symm,hr.symm,he.symm,rfl,hm.symm,by
      change Stage.weight I.A.x W.t = Stage.weight P.x (P.s P.length)
      rw [hx,hf]⟩
  exact ⟨k,l,J,rfl,hr,he,hb',rfl,hl,hn,hm,ht,hi,hf.symm,
    ⟨W,rfl,rfl,rfl,rfl,hkn,rfl,hstrict⟩,hleft,hright,fun hk => (hc hk).2,hp⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## Spent -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule.Runs
open Encode Sections
variable {n k l N : ℕ} {e L X δ : ℝ} {mesh : Bool} {I : Input n δ}
  {J : Chain n k l (Sections.count e n)} (g : Runs I L e N mesh J)
include g

theorem init (h : Large L e X n) :
    0 < J.P.s 0 ∧ L ≤ f J.Q.A (J.P.s 0) ∧ f J.Q.A (J.P.s 0) ≤ L+1/(n:ℝ) := by
  obtain ⟨h₁,_,h₂,h₃⟩ := starts I.A h.Lpos I.pos h.tolerance.1 I.floor
  rw [g.initial,g.data]
  exact ⟨h₁,h₂,h₃.trans (add_le_add_right h.tolerance.2.1 _)⟩

theorem summary (h : Large L e X n) :
    J.P.total = f J.Q.A (J.P.s 0) - f J.Q.A J.Q.s ∧
    ((J.P.length:ℝ)-1)*((1-1/(n:ℝ))*step e n) ≤ J.P.total ∧
      0 ≤ J.P.total := by
  have hp : 0 < (n:ℝ) := by linarith [h.dim]
  have hh (i : ℕ) (hi : i < J.P.length) :
      Stage.gap J.P.x (J.P.s i) (J.P.s (i+1)) =
        f J.Q.A (J.P.s i)-f J.Q.A (J.P.s (i+1)) := by
    have ht := J.P.step i hi
    rw [← J.metric]
    exact difference _ ht.stop ht.dec.le
  have hz (i : ℕ) (hi : i < J.P.length) :
      0 ≤ Stage.gap J.P.x (J.P.s i) (J.P.s (i+1)) := by
    have ht := J.P.step i hi
    rw [hh i hi]
    exact sub_nonneg.mpr (monotone _ ht.stop ht.dec.le)
  have hn : 0 ≤ J.P.total := Finset.sum_nonneg fun i hi => hz i (Finset.mem_range.mp hi)
  refine ⟨?_,?_,hn⟩
  · rw [g.final,← Finset.sum_range_sub' (fun i => f J.Q.A (J.P.s i))]
    exact Finset.sum_congr rfl fun i hi => hh i (Finset.mem_range.mp hi)
  have he := h.pos
  have hb : 0 < Real.log (Sections.first n) := by linarith [h.Lpos,h.first]
  have hv : 0 ≤ (1-1/(n:ℝ))*step e n := by
    have hu : 0 < 1-8*e := by linarith [h.small]
    have hw : 0 ≤ 1-1/(n:ℝ) := by field_simp;linarith [h.dim]
    unfold step;positivity
  by_cases hy : J.P.length=0
  · rw [hy];push_cast;linarith
  have hq : J.P.length = (J.P.length-1)+1 := by omega
  let c := (1-1/(n:ℝ))*step e n
  have hc : ((J.P.length-1:ℕ):ℝ)*c ≤ J.P.total := by
    rw [show ((J.P.length-1:ℕ):ℝ)*c = ∑ _ ∈ Finset.range (J.P.length-1), c by simp]
    refine (Finset.sum_le_sum (g:=fun i => Stage.gap J.P.x (J.P.s i) (J.P.s (i+1))) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        (fun i hi _ => hz i (Finset.mem_range.mp hi)))
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hh i (by omega),g.data]
    exact g.progress i (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hc
  exact hc

theorem charged (h : Large L e X n) :
    Stream.Charged L e (Real.log (Sections.first n)) n J.Q.R J.P.length ∧
      J.Q.R ≤ (n:ℝ)^2 ∧ J.P.total ≤ 2*J.P.L := by
  obtain ⟨hh,hl,hn⟩ := g.summary h
  have hu := (g.init h).2.2
  have h₁ : 0 ≤ f J.Q.A J.Q.s := by
    have hx := monotone J.Q.A le_rfl J.Q.modes.nonneg
    simpa [f] using hx
  have hp : 0 < (n:ℝ) := by linarith [h.dim]
  have h₂ : 1/(n:ℝ) ≤ L := (div_le_iff₀ hp).mpr (by linarith [h.total_lower])
  have h₃ : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [h.dim])
  rw [g.goal]
  unfold Last.R
  refine ⟨⟨mul_nonneg hp.le h₁,?_⟩,?_,by linarith⟩
  · unfold step at hl
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp] at hl
    have hv := (le_div_iff₀ hp).mp (show f J.Q.A (J.P.s 0)-L ≤ 1/(n:ℝ) by linarith)
    nlinarith [congrArg (fun t => (n:ℝ)*t) hh]
  exact (mul_le_mul_of_nonneg_left (show f J.Q.A J.Q.s ≤ n by linarith [h.big])
    hp.le).trans_eq (sq _).symm

theorem price (h : Large L e X n) :
    J.P.target = distortion J.Q.A.x (J.P.s 0) ∧ J.P.target ≤ 2 ∧
    δ/2*Real.exp (-(L+1/(n:ℝ))) ≤ J.P.target ∧
    Real.exp (-(n*(L+1/(n:ℝ))))/2 ≤ J.P.target := by
  have hh : J.P.target = distortion J.Q.A.x (J.P.s 0) := by rw [J.metric];rfl
  rw [hh]
  obtain ⟨hs,_,hf⟩ := g.init h
  rw [g.data] at hf ⊢
  refine ⟨rfl,?_,low I.A hs.le hf I.pos I.floor,high_rate I.A hs.le hf I.tr⟩
  have hn : 0 < (n:ℝ) := by linarith [h.dim]
  rw [distortion,div_le_iff₀ hn]
  exact le_trans (Finset.sum_le_sum (fun i _ => div_le_self (I.A.pos i).le
    (le_add_of_nonneg_right (mul_nonneg hs.le (I.A.pos i).le)))) I.A.tr

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule.Runs

/-! ## Budget -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
open Encode Sections Stage.Pivot
variable {n k l N : ℕ} {e L X δ V : ℝ} {mesh : Bool} {I : Input n δ}
  {J : Chain n k l (Sections.count e n)}

def modest (L : ℝ) (n : ℕ) :=
  ∀ y : ℝ, Real.exp (-(n*(L+1))) ≤ y → y ≤ 2*n → |Real.log y| ≤ (n:ℝ)^2/8

theorem eventual_modest (hL : 0 < L) : ∀ᶠ n : ℕ in atTop, modest L n := by
  filter_upwards [large (8*(L+1)),large 16] with n hn hp
  intro y hy ht
  have hn' : 0 < (n:ℝ) := by linarith
  have h₁ := Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hy)
  have h₂ := Real.log_le_log (Real.exp_pos _) hy
  rw [Real.log_exp] at h₂
  rw [abs_le];constructor <;> nlinarith

structure Room (L e V δ : ℝ) (n : ℕ) : Prop where
  dim : 768 ≤ (n:ℝ)
  cost : 1 ≤ V ∧ V ≤ n
  eps : 1/(n:ℝ) ≤ e
  eig : Real.exp (-(n*(L+1))) ≤ δ/2
  logs : modest L n

theorem room (hL : 0 < L) (he : 0 < e) (hV : 1 ≤ V) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, e/4*Real.exp (-(n*L)) ≤ δ → Room L e V δ n := by
  filter_upwards [large 768,large V,large (1/e),large (8/e),eventual_modest hL]
    with n hn hv hh ht hl
  intro δ hd
  have hp : 0 < (n:ℝ) := by linarith
  refine ⟨hn,⟨hV,hv⟩,?_,?_,hl⟩
  · rw [div_le_iff₀ hp];rw [div_le_iff₀ he] at hh;linarith
  have ha : Real.exp (-(n:ℝ)) ≤ e/8 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ he] at ht
    nlinarith [Real.add_one_le_exp (n:ℝ)]
  rw [show -((n:ℝ)*(L+1)) = -(n:ℝ) + -(n*L) by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(n*L))).le]

namespace Runs
variable (g : Runs I L e N mesh J)
include g

theorem budget (h : Large L e X n) (hr : Room L e V δ n) :
    Budget n J.Q.e J.Q.b J.Q.D V J.Q.a := by
  have hn := hr.dim
  have hp : 0 < (n:ℝ) := by linarith
  have ht : (k:ℝ) ≤ Sections.count e n := by exact_mod_cast J.Q.le
  refine ⟨hr.dim,ht.trans h.tiny,hr.cost,by rw [J.err,g.eps];exact hr.eps,?_,?_,?_⟩
  · rw [g.second]
    have h₀ : 0 < (last n:ℝ) := by unfold last; positivity
    exact ⟨by linarith [h.large],by linarith [Real.log_le_sub_one_of_pos h₀,h.small₂]⟩
  · intro i
    apply hr.logs
    · rw [Last.a,g.data]
      exact hr.eig.trans (I.floor _)
    exact le_trans (Finset.single_le_sum (f:=J.Q.A.x) (fun j _ => (J.Q.A.pos j).le)
      (Finset.mem_univ (J.Q.u (.inl i)))) J.Q.A.tr
  rw [J.target]
  apply hr.logs
  · refine le_trans ?_ (g.price h).2.2.2
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
      (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.exp_le_exp,mul_add,mul_add,mul_one_div,div_self hp.ne']
    linarith
  linarith [(g.price h).2.1]

theorem supplies (h : Large L e X n) :
    1 ≤ J.P.b ∧ 0 < J.P.e ∧ J.P.e ≤ 1/20 ∧
    (pad L e n:ℝ) + J.P.length ≤ pool L e n ∧ 0 < (pad L e n:ℝ) ∧
    J.P.e/(2*(n:ℝ)^2) ≤ 1 := by
  have hn := h.dim
  have hp : 0 < (n:ℝ) := by linarith
  rw [g.first,g.eps]
  refine ⟨by linarith [h.Lpos,h.first],h.pos,h.small,?_,h.toSized.limits.1,?_⟩
  · exact_mod_cast (show pad L e n + J.P.length ≤ pool L e n by unfold pool;have := g.len;omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h.small]

def floorD (L δ : ℝ) := δ/4*Real.exp (-L)
def addCap (n : ℕ) (L e δ : ℝ) := 80*(n:ℝ)^4*L/(e*floorD L δ)
def lastCap (L δ : ℝ) := 1+6/floorD L δ

theorem safe_add (h : Large L e X n) (hr : Room L e (lastCap L δ) δ n) :
    J.Safe n (pad L e n) (addCap n L e δ) (lastCap L δ) (pool L e n) := by
  have hn := hr.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hd : 0 < floorD L δ := by have := I.pos;unfold floorD;positivity
  have hw : floorD L δ ≤ J.P.target := by
    refine le_trans ?_ (g.price h).2.2.1
    rw [floorD,neg_add,Real.exp_add]
    have hx : 1/2 ≤ Real.exp (-(1/(n:ℝ))) := by
      rw [Real.exp_neg,one_div,inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      rw [←Real.le_log_iff_exp_le (by norm_num),div_le_iff₀ hp];nlinarith [logtwo]
    have := I.pos
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ δ*Real.exp (-L) by positivity)]
  obtain ⟨hb,he,hu,ht,hs,hx⟩ := g.supplies h
  obtain ⟨_,hv,hc⟩ := g.charged h
  have hh := (g.price h).2.1
  refine ⟨?_,by linarith,ht,hs,g.budget h hr,?_,hv⟩
  · have hm := J.P.additive_limit hc (by linarith) hb he hu hd hw hh
    rw [g.goal,g.eps] at hm
    exact hm
  have hd' : 0 < J.P.target := J.P.Dpos
  have hy := mul_le_mul_of_nonneg_right hx hd'.le
  have hz : 6 ≤ lastCap L δ*J.P.target := by
    rw [lastCap,add_mul,one_mul,div_mul_eq_mul_div]
    have hm := (le_div_iff₀ hd).mpr (show 6*floorD L δ ≤ 6*J.P.target by linarith)
    linarith
  rw [J.target];nlinarith

theorem safe_zero (h : Large L e X n) (hr : Room L e (1+100*L) δ n) :
    J.Safe (40*n*J.P.L*J.P.target) (pad L e n) (1000*(n:ℝ)^4*L^2) (1+100*L)
      (pool L e n) := by
  have hn := h.dim
  obtain ⟨hb,he,hu,ht,hs,hx⟩ := g.supplies h
  obtain ⟨_,hv,hc⟩ := g.charged h
  refine ⟨?_,by linarith,ht,hs,g.budget h hr,?_,hv⟩
  · have hh := J.P.zero_limit hc (by linarith) hb he hu (by rw [g.goal];exact h.total_lower)
    rw [g.goal] at hh ⊢
    exact hh
  rw [J.target,g.goal]
  have hd : 0 < J.P.target := J.P.Dpos
  nlinarith [mul_le_mul_of_nonneg_right hx hd.le,mul_le_mul_of_nonneg_right h.total_lower hd.le,
    mul_le_mul_of_nonneg_right hn hd.le]

end Runs
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## Combined -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
open Encode Sections Stage.Pivot
variable {n N M H : ℕ} {e L X Y δ V D c : ℝ} {mesh : Bool}

structure Service (n : ℕ) (δ L e : ℝ) (N : ℕ) (mesh : Bool) where
  I : Input n δ
  k : ℕ
  l : ℕ
  J : Chain n k l (Sections.count e n)
  runs : Runs I L e N mesh J

theorem service (h : Large L e X n) (I : Input n δ) (N : ℕ) (mesh : Bool) :
    ∃ Q : Service n δ L e N mesh, Q.I = I := by
  obtain ⟨k,l,J,hJ⟩ := construct h I N mesh
  exact ⟨⟨I,k,l,J,hJ⟩,rfl⟩

abbrev Early (M n : ℕ) (L e : ℝ) := Library M (pool L e n) n (Sections.first n)
abbrev Late (H n : ℕ) (e : ℝ) := Bank H (Sections.count e n) (last n) n
abbrev earlyLaw (M n : ℕ) (L e : ℝ) := Pool.draws
  (Pool.draws (columns n (Sections.first n)) (pool L e n)) M
abbrev lateLaw (H n : ℕ) (e : ℝ) :=
  Pool.draws (Block.source (Sections.count e n) (last n) n) H
abbrev draws (M H n : ℕ) (L e : ℝ) := (earlyLaw M n L e).prod (lateLaw H n e)

def Service.query (Q : Service n δ L e N mesh) (h : 0 < (Q.k:ℝ)) : Block.Query e n :=
  ⟨Q.k,Q.l,address Q.J.Q.le,Q.J.Q.u,Q.J.Q.U,fun j => Q.J.Q.A.x (Q.J.Q.u (.inr j)),
    p Q.J.Q.A Q.J.Q.s,positive _ Q.J.Q.modes.nonneg _,Q.J.Q.modes.rest,Q.runs.split h⟩

theorem Service.event (Q : Service n δ L e N mesh) (h : 0 < (Q.k:ℝ)) (Z : Late H n e)
    (j : Fin H) (hh : (Q.query h).valid mesh (Z j)) : Q.J.Q.event Z j := by
  rw [Last.event,Q.J.mesh,Q.runs.grid,Q.runs.second,Q.J.err,Q.runs.eps]
  exact hh

variable {I T : Type} [Fintype I] [Fintype T]

def accepted (Q : I → Service n δ L e N mesh) (ν : T → Measure (Vec n))
    (c : ℝ) (z : Early M n L e × Late H n e) :=
  (∀ i t, ∃ j, (ν t).real ((Q i).J.P.fails (pad L e n) (z.1 j)) ≤ Real.exp (-c)) ∧
  (∀ i, (Q i).J.Q.ready z.2)

theorem product_bad {U W : Type} [MeasurableSpace U] [MeasurableSpace W] (μ : Measure U)
    (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (P : U → Prop) (Q : W → Prop)
    (hp : μ.real {x | ¬P x} ≤ Real.exp (-X)) (hq : ν.real {w | ¬Q w} ≤ Real.exp (-X)) :
    (μ.prod ν).real {z | ¬(P z.1 ∧ Q z.2)} ≤ 2*Real.exp (-X) := by
  have hx : (μ.prod ν).real (Prod.fst ⁻¹' {x | ¬P x}) ≤ μ.real {x | ¬P x} := by
    rw [measureReal_def,measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((Measure.le_map_apply measurable_fst.aemeasurable _).trans_eq
      (by rw [Measure.map_fst_prod,measure_univ,one_smul]))
  have hy : (μ.prod ν).real (Prod.snd ⁻¹' {w | ¬Q w}) ≤ ν.real {w | ¬Q w} := by
    rw [measureReal_def,measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((Measure.le_map_apply measurable_snd.aemeasurable _).trans_eq
      (by rw [Measure.map_snd_prod,measure_univ,one_smul]))
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (hx.trans hp) (hy.trans hq)))
  exact fun z hz => not_and_or.mp hz

theorem simultaneous_books (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ {M H N : ℕ} {δ L X Y D V c : ℝ} {mesh : Bool}
      {I T : Type} [Fintype I] [Fintype T] (Q : I → Service n δ L e N mesh)
      (ν : T → Measure (Vec n)) [∀ t, IsProbabilityMeasure (ν t)],
      (Fintype.card I:ℝ) ≤ Real.exp X → (Fintype.card T:ℝ) ≤ Real.exp (Y-X) →
      Amplifies L e Y X D V c n M → 800*X ≤ H*e^3*Real.log (last n) →
      reliability n (Sections.first n) N e (Real.log (Sections.first n)) (Real.exp (-D)) mesh →
      (draws M H n L e).real {z | ¬accepted Q ν c z} ≤ 2*Real.exp (-X) := by
  classical
  filter_upwards [Block.stage_two he hu] with n hn
  intro M H N δ L X Y D V c mesh I T iI iT Q ν hp hI hT hM hH hr
  refine product_bad (earlyLaw M n L e) (lateLaw H n e)
    (fun A => ∀ i t, ∃ j, (ν t).real ((Q i).J.P.fails (pad L e n) (A j)) ≤ Real.exp (-c))
    (fun Z => ∀ i, (Q i).J.Q.ready Z) ?_ ?_
  · have hc : (Fintype.card (I × T):ℝ) ≤ Real.exp Y := by
      rw [Fintype.card_prod,Nat.cast_mul]
      exact (mul_le_mul hI hT (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [←Real.exp_add,add_sub_cancel])
    have hv (a : I × T) : reliability n (Sections.first n) (Q a.1).J.P.N (Q a.1).J.P.e
        (Q a.1).J.P.b (Real.exp (-D)) (Q a.1).J.P.mesh := by
      have g := (Q a.1).runs
      rw [g.scan,g.eps,g.first,g.grid]
      exact hr
    simpa only [Prod.forall] using Plan.across (fun a : I × T => ν a.2)
      (fun a => (Q a.1).J.P) hM hc hv
  let S := {i : I // 0 < ((Q i).k:ℝ)}
  have hc : (Fintype.card S:ℝ) ≤ Real.exp X :=
    le_trans (by exact Nat.cast_le.mpr (Fintype.card_subtype_le (fun i => 0 < ((Q i).k:ℝ)))) hI
  refine le_trans (measureReal_mono ?_)
    (hn mesh H X (fun i : S => (Q i.1).query i.2) hc hH)
  intro Z hZ hv
  apply hZ
  intro i hi
  obtain ⟨j,hj⟩ := hv ⟨i,hi⟩
  exact ⟨j,(Q i).event hi Z j hj⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
