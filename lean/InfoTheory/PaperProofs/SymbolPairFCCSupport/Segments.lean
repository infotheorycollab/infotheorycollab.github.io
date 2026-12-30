module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Cells
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Column segments and the correction for cutting a cycle at every
column. In a full group the incoming and cut edges have equal totals,
so only the two ends of the primitive traversal cost reads. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Chain := ℕ → Color

def plain : Chain := fun _ => black
def segment (k : ℕ) (d : Chain) (x : Color) :=
  fragment k fun i => pattern (xorColor (d i) x)
def layer (k n : ℕ) (skip : Bool) (d h : Chain) :=
  groupWord n skip fun i => segment k d (h i)
def piece (k n M : ℕ) (skip : Bool) (d h : Chain) :=
  serial M fun j => layer k n (skip && decide (j=0)) d (fun i => h (j*n+i))

def change (h g : Chain) : Chain := fun i => xorColor (h i) (g i)
def segmentScore (k : ℕ) (d : Chain) (a b : ℝ) :=
  ∀ x, reads (segment k d x) + joinCost (segment k d x) (segment k d x) = a + b*active x
def regular (n : ℕ) (h : Chain) :=
  (Uniform n h ∧ Independent n h) ∨ ∃ x, ∀ i < n, h i = x
def regularGroups (n M : ℕ) (h : Chain) :=
  ∀ j < M, regular n (fun i => h (j*n+i))

variable {k n M : ℕ} {d h : Chain} {a b : ℝ}

theorem segment_length (k : ℕ) (d : Chain) (x : Color) :
    (segment k d x).length = 3*(k-1) := by
  simp [segment,fragment,serial_length,pattern,Nat.mul_comm]

theorem segment_diff (k : ℕ) (d e : Chain) (x y : Color) :
    diff (segment k d x) (segment k e y) = segment k (change d e) (xorColor x y) := by
  unfold segment fragment
  rw [serial_diff (by intros; rfl)]
  simp only [pattern_diff,change]
  exact congrArg _ (funext fun i => congrArg pattern (xor_shuffle _ _ _ _))

theorem layer_length (hn : 2 ≤ n) (k : ℕ) (s : Bool) (d h : Chain) :
    (layer k n s d h).length + bit s * (3*(k-1)) = n*(3*(k-1)) := by
  exact group_length hn (fun _ _ => segment_length _ _ _) _

theorem layer_diff (hn : 2 ≤ n) (k : ℕ) (s : Bool) (d e h g : Chain) :
    diff (layer k n s d h) (layer k n s e g) = layer k n s (change d e) (change h g) := by
  unfold layer
  rw [group_diff hn (by intros; rw [segment_length,segment_length])]
  simp [segment_diff,change]

theorem piece_length (hn : 2 ≤ n) (hm : 1 ≤ M) (k : ℕ) (s : Bool) (d h : Chain) :
    (piece k n M s d h).length + bit s * (3*(k-1)) = M*n*(3*(k-1)) := by
  have hb (j : ℕ) : bit (s && decide (j=0)) = if j=0 then bit s else 0 := by
    by_cases h : j=0 <;> simp [h,bit]
  have he := sum_congr (s₁ := range M) rfl
    (fun j _ => layer_length hn k (s && decide (j=0)) d (fun i => h (j*n+i)))
  simp only [hb,sum_add_distrib,← Finset.sum_mul,sum_ite_eq',mem_range,
    show 0<M from hm,ite_true,sum_const,card_range,smul_eq_mul] at he
  rw [piece,serial_length]
  exact he

theorem piece_diff (hn : 2 ≤ n) (k M : ℕ) (s : Bool) (d e h g : Chain) :
    diff (piece k n M s d h) (piece k n M s e g) = piece k n M s (change d e) (change h g) := by
  unfold piece
  rw [serial_diff]
  · simp only [layer_diff hn];rfl
  intro j _
  have he := layer_length hn k (s && decide (j=0)) d (fun i => h (j*n+i))
  have ht := layer_length hn k (s && decide (j=0)) e (fun i => g (j*n+i))
  omega

theorem segment_rim (hk : 2 ≤ k) (d : Chain) (x y : Color) :
    joinCost (segment k d x) (segment k d y) =
      rim (xorColor (d (k-1)) x) (xorColor (d 1) y) := by
  have he (z : Color) := fragment_end (f := fun i => pattern (xorColor (d i) z)) hk
    (by intros;simp [pattern])
  have h0 (z : Color) : segment k d z ≠ [] := List.ne_nil_of_length_pos (he z).2.2
  rw [joinCost,ite_eq_right (not_or.mpr ⟨h0 x,h0 y⟩),segment,segment,(he x).2.1,(he y).1]
  rfl

theorem segment_account (hk : 2 ≤ k) (d : Chain) (x : Color) :
    reads (segment k d x) + joinCost (segment k d x) (segment k d x) +
      3*active (xorColor (d 0) x) =
    2*(∑ i ∈ range k, active (xorColor (d i) x)) +
      ∑ i ∈ range k, rim (xorColor (d i) x) (xorColor (d (adjacent k i)) x) := by
  have he := fragment_cycle (f := fun i => pattern (xorColor (d i) x)) hk (by intros;simp [pattern])
  simp only [pattern_reads,pattern_cost,rim_same,sum_add_distrib,← Finset.mul_sum] at he
  unfold segment
  linarith

theorem plain_score (hk : 2 ≤ k) : segmentScore k plain 0 (3*(k-1:ℝ)) := by
  intro x
  have h := segment_account hk plain x
  simp only [plain,zero_xor,rim_same,sum_const,card_range,nsmul_eq_mul] at h
  linarith

theorem joint_score (hk : 2 ≤ k) (h0 : d 0 = black) (hu : Uniform k d)
    (hi : Independent k d) : segmentScore k d (9/4*k) (-3) := by
  intro x
  have h := segment_account hk d x
  have h1 := hu.shift x active
  rw [sum_active] at h1
  have h2 := hi (fun c e => rim (xorColor x c) (xorColor x e))
  rw [sum_pair_rim] at h2
  rw [h0,zero_xor] at h
  simp_rw [fun i => xor_swap (d i) x] at h
  linarith

theorem rim_cancel (hn : 2 ≤ n) (hr : regular n h) (x y : Color) :
    ∑ i ∈ range n, rim (xorColor x (h i)) (xorColor y (h (adjacent n i))) =
    ∑ i ∈ range n, rim (xorColor x (h i)) (xorColor y (h i)) := by
  rcases hr with ⟨hu,hi⟩|⟨z,hz⟩
  · have h1 := hu (fun c => rim (xorColor x c) (xorColor y c))
    rw [sum_rim] at h1
    have h2 := hi (fun c e => rim (xorColor x c) (xorColor y e))
    rw [sum_pair_rim] at h2
    linarith
  · apply sum_congr rfl
    intro i hi
    rw [hz _ (mem_range.mp hi), hz (adjacent n i) (by unfold adjacent;split_ifs <;> omega)]

theorem layer_score (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : regular n h)
    (he : segmentScore k d a b) (s : Bool) (hz : s = true → h 0 = black) :
    a*(n-bit s:ℝ) + b*(∑ i ∈ range n, active (h i)) ≤ reads (layer k n s d h) + 2 := by
  have hp (i : ℕ) (_ : i<n) : 0 < (segment k d (h i)).length := by rw [segment_length];omega
  have h1 := group_lower hn hp s
  have h2 := sum_congr (s₁ := range n) rfl (fun i _ => he (h i))
  simp only [sum_add_distrib,segment_rim hk,rim_cancel hn hr] at h1 h2
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum] at h2
  have h3 : (bit s:ℝ) * reads (segment k d (h 0)) ≤ bit s * a := by
    cases s
    · simp [bit]
    · have hh := he (h 0)
      have hx : active (h 0) = 0 := by rw [hz rfl]; simp [active]
      rw [hx,mul_zero,add_zero] at hh
      simp [bit]
      linarith [(join_bounds (segment k d (h 0)) (segment k d (h 0))).1]
  unfold layer
  linarith

theorem piece_score (hk : 2 ≤ k) (hn : 2 ≤ n) (hm : 1 ≤ M)
    (hr : regularGroups n M h) (he : segmentScore k d a b) (s : Bool)
    (hz : s = true → h 0 = black) :
    a*((M*n:ℝ)-bit s) + b*(∑ i ∈ range (M*n), active (h i)) ≤
      reads (piece k n M s d h) + 2*M := by
  have hb (j : ℕ) : (bit (s && decide (j=0)):ℝ) = if j=0 then (bit s:ℝ) else 0 := by
    by_cases h : j=0 <;> simp [h,bit]
  have ht := sum_le_sum (s := range M)
    (fun j hj => layer_score hk hn (hr j (mem_range.mp hj)) he (s && decide (j=0))
      (by intro heq; simp only [Bool.and_eq_true,decide_eq_true_eq] at heq
          simpa [heq.2] using hz heq.1))
  simp only [hb,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,sum_ite_eq',mem_range,
    show 0<M from hm,ite_true,sum_const,card_range,nsmul_eq_mul] at ht
  rw [piece,split_sum]
  linarith [serial_lower M (fun j => layer k n (s && decide (j=0)) d (fun i => h (j*n+i)))]

theorem regular_rows {A B : Tile} (ha : CycleGH n A) (M u v : ℕ) :
    regularGroups n M (delta (tensor B A n) u v) := by
  intro j _
  let x := delta B (u/n) (v/n) j
  have hn := ha.pos
  by_cases he : u%n = v%n
  · right
    refine ⟨x,?_⟩
    intro i hi
    dsimp only
    rw [tensor_delta hi,he]
    simp [delta,x]
  left
  have hu := ha.balanced _ (Nat.mod_lt u hn) _ (Nat.mod_lt v hn) he
  have hv := ha.joint _ (Nat.mod_lt u hn) _ (Nat.mod_lt v hn) he
  constructor
  · intro f
    rw [← hu.shift x f]
    congr 1
    exact sum_congr rfl fun i hi => by dsimp only;rw [tensor_delta (mem_range.mp hi)]
  · intro f
    rw [← hv.shift x f]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn' := ha.large
    dsimp only
    rw [tensor_delta (mem_range.mp hi),
      tensor_delta (show adjacent n i < n by unfold adjacent;split_ifs <;> omega)]

theorem active_rows {A : Tile} (ha : GH n A) {u v : ℕ}
    (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    ∑ i ∈ range n, active (delta A u v i) = 3/4*n := by
  have ht := ha.balanced u hu v hv hne active
  rw [sum_active] at ht
  linarith

def block (k n M : ℕ) (A B : Tile) (u : ℕ) :=
  piece (k+1) n M true plain (tensor B A n u)

theorem block_length {A B : Tile} (ha : CycleGH n A) (hb : GH M B) (k u : ℕ) :
    (block k n M A B u).length = 3*k*(M*n-1) := by
  have h := piece_length ((show 2 ≤ 16 by decide).trans ha.large) hb.pos (k+1) true plain (tensor B A n u)
  simp only [bit,Nat.add_sub_cancel,one_mul] at h
  unfold block
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (3*k)]
  omega

theorem primitive_block {A B : Tile} (ha : CycleGH n A) (hb : GH M B)
    (hk : 1 ≤ k) {u v : ℕ} (hu : u < M*n) (hv : v < M*n) (hne : u ≠ v) :
    9/4*k*(M*n:ℝ)-2*M ≤ interiorDistance (block k n M A B u) (block k n M A B v) := by
  have hn := (show 2 ≤ 16 by decide).trans ha.large
  have ht := hb.tensor ha.toGH
  have hz : delta (tensor B A n) u v 0 = black := by
    rw [delta, ht.origin _ hu,ht.origin _ hv,xor_self]
  have he := piece_score (show 2 ≤ k+1 by omega) hn hb.pos
    (regular_rows (B := B) ha M u v) (plain_score (by omega)) true (fun _ => hz)
  rw [active_rows ht hu hv hne] at he
  have hp : change plain plain = plain := by funext i;simp [change,plain]
  rw [interiorDistance,block,block,piece_diff hn,hp]
  change _ ≤ reads (piece (k+1) n M true plain (delta (tensor B A n) u v))
  push_cast at he
  linarith

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! The 64-piece construction. The low digit indexes the fast field
cycle, the next digit the order-12 factors and the high digit the
order-64 seed. Both additive losses in Lemma 5 are explicit. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

structure Frame where
  K : ℕ
  n : ℕ
  M : ℕ
  C : Tile
  A : Tile
  B : Tile
  hc : CycleGH K C
  ha : CycleGH n A
  hb : GH M B

namespace Frame
variable (F : Frame)
def Q := F.M*F.n
def L := 64*F.Q
def N := 3*(F.K-1)*(F.L-1)
def width (r : ℕ) := 3*(F.K-1)*(F.Q - bit (decide (r=0)))
def innerTile := tensor outer64 (tensor F.B F.A F.n) F.Q
def column (r v : ℕ) : Chain := fun i => xorColor (outer64 (v/F.Q) r) (tensor F.B F.A F.n (v%F.Q) i)
def part (r u v : ℕ) := piece F.K F.n F.M (decide (r=0)) (F.C u) (F.column r v)
def score (r u w v z : ℕ) := interiorDistance (F.part r u v) (F.part r w z)
def hits (r v z : ℕ) := ∑ i ∈ range F.Q, active (change (F.column r v) (F.column r z) i)

theorem positive : 1 ≤ F.Q := by
  exact Nat.mul_pos F.hb.pos F.ha.pos
theorem whole : GH F.L F.innerTile := by
  exact outer64_gh.tensor (F.hb.tensor F.ha.toGH)
theorem ng : 2 ≤ F.n := by
  exact le_trans (by decide : 2 ≤ 16) F.ha.large
theorem kg : 2 ≤ F.K := by
  exact le_trans (by decide : 2 ≤ 16) F.hc.large

theorem column_delta (r v z i : ℕ) :
    change (F.column r v) (F.column r z) i =
    xorColor (delta outer64 (v/F.Q) (z/F.Q) r)
      (delta (tensor F.B F.A F.n) (v%F.Q) (z%F.Q) i) := by
  exact xor_shuffle _ _ _ _

theorem regular (r v z : ℕ) :
    regularGroups F.n F.M (change (F.column r v) (F.column r z)) := by
  intro j hj
  simp_rw [F.column_delta]
  rcases regular_rows (B := F.B) F.ha F.M (v%F.Q) (z%F.Q) j hj with ⟨hu,hi⟩|⟨c,hc⟩
  · exact Or.inl ⟨hu.shift _,hi.shift _⟩
  · right
    exact ⟨_,fun i h => congrArg (xorColor _) (hc i h)⟩

theorem start {v z r : ℕ} (hv : v < F.L) (hz : z < F.L) (hr : decide (r=0) = true) :
    change (F.column r v) (F.column r z) 0 = black := by
  have he : r=0 := of_decide_eq_true hr
  subst r
  rw [column_delta,← tensor_delta F.positive,Nat.zero_mul,Nat.zero_add]
  change delta F.innerTile v z 0 = black
  rw [delta,F.whole.origin _ hv,F.whole.origin _ hz,xor_self]

theorem part_length (r u v : ℕ) : (F.part r u v).length = F.width r := by
  have he := piece_length F.ng F.hb.pos F.K (decide (r=0)) (F.C u) (F.column r v)
  rw [part,width,Nat.mul_sub,Nat.mul_comm (3*(F.K-1)),Nat.mul_comm _ (bit _)]
  exact Nat.eq_sub_of_add_eq he

theorem width_as_real (r : ℕ) :
    (F.width r:ℝ) = 3*(F.K-1:ℝ)*(F.Q-bit (decide (r=0)):ℝ) := by
  have h : bit (decide (r=0)) ≤ F.Q := by
    have := F.positive
    cases decide (r=0) <;> simp [bit, this]
  rw [width,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_sub (show 1 ≤ F.K from le_trans (by decide) F.kg)]
  norm_num

set_option maxHeartbeats 500000 in
theorem length_sum : ∑ r ∈ range 64, F.width r = F.N := by
  have h (r : ℕ) : bit (decide (r=0)) ≤ F.Q := by
    have := F.positive
    cases decide (r=0) <;> simp [bit, this]
  have he (r : ℕ) : bit (decide (r=0)) = if r=0 then 1 else 0 := by
    by_cases hi : r=0 <;> simp [hi,bit]
  unfold width N L
  rw [← Finset.mul_sum]
  have hh := sum_congr (s₁ := range 64) rfl (fun i _ => Nat.sub_add_cancel (h i))
  rw [sum_add_distrib] at hh
  apply congrArg (fun q => 3*(F.K-1)*q)
  apply Nat.eq_sub_of_add_eq
  have ht : ∑ i ∈ range 64, bit (decide (i=0)) = 1 := by simp [he]
  rw [ht,sum_const,card_range,smul_eq_mul] at hh
  exact hh

theorem N_as_real : (F.N:ℝ) = 3*(F.K-1:ℝ)*(F.L-1:ℝ) := by
  have hn := F.whole.pos
  have hk := F.kg
  rw [N,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub (show 1 ≤ F.K by omega)]
  norm_num

theorem hits_sum (v z : ℕ) :
    ∑ r ∈ range 64, F.hits r v z = ∑ i ∈ range F.L, active (delta F.innerTile v z i) := by
  unfold L
  rw [split_sum]
  apply sum_congr rfl
  intro r _
  unfold hits
  apply sum_congr rfl
  intro i hi
  rw [column_delta,innerTile,tensor_delta (mem_range.mp hi)]

theorem shared {v z : ℕ} (hv : v < F.L) (hz : z < F.L) (hne : v ≠ z) (u : ℕ → ℕ) :
    3/4*(F.N:ℝ)+9/4*(F.K-1:ℝ)-128*F.M ≤
      ∑ r ∈ range 64, F.score r (u r) (u r) v z := by
  have hs (r : ℕ) :
      3*(F.K-1:ℝ)*F.hits r v z ≤ F.score r (u r) (u r) v z + 2*F.M := by
    have ht := piece_score F.kg F.ng F.hb.pos (F.regular r v z)
      (plain_score F.kg) _ (F.start hv hz)
    have he : change (F.C (u r)) (F.C (u r)) = plain := by funext i;simp [change,plain]
    rw [score,interiorDistance,part,part,piece_diff F.ng,he]
    simpa only [zero_mul,zero_add,hits,Q] using ht
  have hh := sum_le_sum (s := range 64) (fun r _ => hs r)
  rw [← Finset.mul_sum,F.hits_sum, active_rows F.whole hv hz hne,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul] at hh
  rw [N_as_real]
  norm_num at hh
  linarith

theorem distinct {u w v z : ℕ} (hu : u < F.K) (hw : w < F.K) (hne : u ≠ w)
    (hv : v < F.L) (hz : z < F.L) (r : ℕ) :
    9/4*F.K*(F.Q-bit (decide (r=0)):ℝ) - 3*F.hits r v z ≤
      F.score r u w v z + 2*F.M := by
  have he : delta F.C u w 0 = black := by
    rw [delta,F.hc.origin _ hu,F.hc.origin _ hw,xor_self]
  have ht := piece_score F.kg F.ng F.hb.pos (F.regular r v z)
    (joint_score F.kg he (F.hc.balanced u hu w hw hne) (F.hc.joint u hu w hw hne)) _
    (F.start hv hz)
  rw [score,interiorDistance,part,part,piece_diff F.ng]
  rw [Q,Nat.cast_mul,sub_eq_add_neg,← neg_mul]
  exact ht

theorem single {u w v z : ℕ} (hu : u < F.K) (hw : w < F.K) (hne : u ≠ w)
    (hv : v < F.L) (hz : z < F.L) (r : ℕ) :
    3/4*F.width r - 3/4*(F.L/64:ℝ) - 5*F.M ≤ F.score r u w v z := by
  have hm : (1:ℝ) ≤ F.M := by exact_mod_cast F.hb.pos
  have ht : F.hits r v z ≤ F.Q := by
    have hh := sum_le_sum (s := range F.Q) (f := fun i => active (change
      (F.column r v) (F.column r z) i)) (g := fun _ => (1:ℝ))
      (fun i _ => by unfold active;split <;> norm_num)
    simpa only [hits,sum_const,card_range,nsmul_eq_mul,mul_one] using hh
  have hb : (bit (decide (r=0)):ℝ) ≤ 1 := by cases decide (r=0) <;> simp [bit]
  rw [width_as_real,L,Nat.cast_mul]
  norm_num
  linarith [F.distinct hu hw hne hv hz r]

theorem all_distinct {u w : ℕ → ℕ} {v z : ℕ}
    (hu : ∀ r < 64, u r < F.K) (hw : ∀ r < 64, w r < F.K)
    (hne : ∀ r < 64, u r ≠ w r) (hv : v < F.L) (hz : z < F.L) :
    3/4*(F.N:ℝ) - 131*F.M ≤ ∑ r ∈ range 64, F.score r (u r) (w r) v z := by
  have he := sum_le_sum (s := range 64) (fun r hr =>
    F.distinct (hu r (mem_range.mp hr)) (hw r (mem_range.mp hr)) (hne r (mem_range.mp hr)) hv hz r)
  have hb (r : ℕ) : (bit (decide (r=0)):ℝ) = if r=0 then 1 else 0 := by
    by_cases hi : r=0 <;> simp [hi,bit]
  have ht : ∑ i ∈ range F.L, active (delta F.innerTile v z i) ≤ 3/4*F.L := by
    by_cases h : v=z
    · subst z; simp [delta,active]
    exact (active_rows F.whole hv hz h).le
  have hm : (1:ℝ) ≤ F.M := by exact_mod_cast F.hb.pos
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,F.hits_sum,sum_sub_distrib,
    sum_add_distrib] at he
  simp only [hb,sum_ite_eq',mem_range,show 0<64 by decide,ite_true,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_ofNat] at he
  rw [N_as_real]
  have hl : (F.L:ℝ) = 64*F.Q := by simp [L]
  rw [hl] at ht ⊢
  linarith

end Frame
end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Deterministic upward rounding to a mixed order. Compactness makes
irrational rotation uniform in the target, with a finite search over
the exponents of 12. -/
open Filter Real
open scoped Topology
namespace InfoTheory.PaperProofs.SymbolPairFCC

def period4 := log 4
abbrev OrbitCircle := AddCircle period4
def step12 : OrbitCircle := ↑(log 12)
theorem period4_pos : 0 < period4 := by
  exact Real.log_pos (by norm_num)
local instance : Fact (0 < period4) := ⟨period4_pos⟩

theorem dense_step : DenseRange (fun n : ℕ => n • step12) := by
  apply denseRange_zsmul_iff_nsmul.mp
  rw [AddCircle.denseRange_zsmul_iff]
  by_contra hn
  let n := addOrderOf step12
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  have he : n • step12 = 0 := addOrderOf_nsmul_eq_zero _
  rw [step12,← AddCircle.coe_nsmul] at he
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_of_pos_iff period4 period4_pos
    (show 0 < n • log 12 by rw [nsmul_eq_mul];exact mul_pos (by positivity) (log_pos (by norm_num)))).mp he
  rw [nsmul_eq_mul,nsmul_eq_mul,period4,← log_pow,← log_pow] at hm
  have h : (4:ℕ)^m = 12^n := by
    exact_mod_cast log_injOn_pos (by rw [Set.mem_Ioi];positivity) (by rw [Set.mem_Ioi];positivity) hm
  have h3 : 3 ∣ (4:ℕ)^m := by rw [h];exact dvd_pow (by decide) hp.ne'
  exact (show ¬3 ∣ 4 by decide) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h3)

theorem mesh {r : ℝ} (hr : 0 < r) :
    ∃ B : ℕ, ∀ x : ℝ, ∃ b ≤ B, ∃ d ∈ Set.Ioo 0 r,
      ((d+x-b*log 12 : ℝ) : OrbitCircle) = 0 := by
  let U : Set OrbitCircle := (fun x : ℝ => (x:OrbitCircle)) '' Set.Ioo 0 r
  have hu : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : U.Nonempty := (Set.nonempty_Ioo.mpr hr).image _
  let V (b : ℕ) := {x : OrbitCircle | b • step12 - x ∈ U}
  have hv (b : ℕ) : IsOpen (V b) := hu.preimage ((continuous_const (y := b • step12)).sub continuous_id)
  have hall : Set.univ ⊆ ⋃ b, V b := by
    intro x _
    obtain ⟨z,hz⟩ := hne
    obtain ⟨b,hb⟩ := dense_step.exists_mem_open (hu.preimage (continuous_id.sub (continuous_const (y := x))))
      ⟨z+x,by simpa using hz⟩
    exact Set.mem_iUnion.mpr ⟨b,hb⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V hv hall
  refine ⟨t.sup id,fun x => ?_⟩
  obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (x:OrbitCircle)))
  obtain ⟨d,hd,he⟩ := h
  refine ⟨b,Finset.le_sup (f := id) hb,d,hd,?_⟩
  rw [AddCircle.coe_sub,AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul]
  change (d:OrbitCircle)+x - b • step12 = 0
  change (d:OrbitCircle) = _ at he
  rw [he,sub_add_cancel,sub_self]

theorem dense_product {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∀ p ≥ R, ∀ C ≥ R,
      ∃ a b : ℕ, 2 ≤ a ∧ 12^b ≤ C ∧ p ≤ 4^a*12^b ∧
        ((4^a*12^b:ℕ):ℝ) ≤ (1+ε)*p := by
  obtain ⟨B,hB⟩ := mesh (r := log (1+ε)) (log_pos (by linarith))
  refine ⟨16*12^B,fun p hp C hc => ?_⟩
  obtain ⟨b,hb,d,hd,he⟩ := hB (log p)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 16*12^B) hp
  have h1 := Nat.pow_le_pow_right (by decide : 0<12) hb
  have h2 : (16:ℝ)*12^b ≤ p := by exact_mod_cast (Nat.mul_le_mul_left 16 h1).trans hp
  have h3 := log_le_log (by positivity) h2
  rw [log_mul (by norm_num) (by positivity),log_pow,show (16:ℝ)=4^2 by norm_num,log_pow] at h3
  norm_num at h3
  have h4 := period4_pos
  unfold period4 at h4
  obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_of_pos_iff period4 period4_pos
    (show 0 < d+log p-b*log 12 by linarith [hd.1])).mp he
  rw [nsmul_eq_mul,period4] at ha
  have h5 : (2:ℝ) ≤ a := le_of_mul_le_mul_right (by linarith [hd.1]) h4
  refine ⟨a,b,by exact_mod_cast h5,by omega,?_,?_⟩
  · have h : (p:ℝ) ≤ 4^a*12^b := by
      apply (log_le_log_iff hp0 (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      linarith [hd.1]
    exact_mod_cast h
  · push_cast
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    linarith [hd.2]

structure OrderPair where
  a : ℕ
  b : ℕ

def OrderPair.size (u : OrderPair) := 4^u.a*12^u.b
def trial (p b : ℕ) : OrderPair :=
  ⟨max 2 (Nat.clog 4 ((p+12^b-1)/12^b)), b⟩

theorem trial_opt (p b : ℕ) :
    2 ≤ (trial p b).a ∧ p ≤ (trial p b).size ∧
      ∀ a ≥ 2, p ≤ 4^a*12^b → (trial p b).a ≤ a := by
  have hh (q : ℕ) : (p+12^b-1)/12^b ≤ q ↔ p ≤ q*12^b := by
    have hp : 0 < 12^b := by positivity
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  simp only [trial,OrderPair.size]
  refine ⟨le_max_left _ _, (hh _).mp ?_,?_⟩
  · exact (Nat.le_pow_clog (by decide : 1<4) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  intro a ha hp
  exact max_le ha (Nat.clog_le_of_le_pow ((hh _).mpr hp))

def search (p : ℕ) : ℕ → OrderPair
  | 0 => trial p 0
  | b+1 =>
    let u := search p b
    let v := trial p (b+1)
    if v.size < u.size then v else u

theorem search_opt (p B : ℕ) :
    2 ≤ (search p B).a ∧ (search p B).b ≤ B ∧ p ≤ (search p B).size ∧
      ∀ b ≤ B, (search p B).size ≤ (trial p b).size := by
  induction B with
  | zero =>
    rw [search]
    exact ⟨(trial_opt p 0).1,le_rfl,(trial_opt p 0).2.1,fun b h => by simp [show b=0 by omega]⟩
  | succ B ih =>
    simp only [search]
    obtain ⟨ha,hb,hp,ht⟩ := ih
    have h := trial_opt p (B+1)
    split
    · refine ⟨h.1,le_rfl,h.2.1,?_⟩
      intro b hle
      rcases hle.eq_or_lt with e|e
      · rw [e]
      exact le_trans (le_of_lt (by assumption)) (ht b (by omega))
    · refine ⟨ha,by omega,hp,?_⟩
      intro b hle
      rcases hle.eq_or_lt with e|e
      · rw [e];exact le_of_not_gt (by assumption)
      exact ht b (by omega)

def roundOrder (p C : ℕ) := search p (Nat.log 12 C)

theorem rounded {p C : ℕ} (hp : 16 ≤ p) (hc : 1 ≤ C) :
    2 ≤ (roundOrder p C).a ∧ 12^(roundOrder p C).b ≤ C ∧
      p ≤ (roundOrder p C).size ∧ (roundOrder p C).size ≤ 4*p := by
  obtain ⟨ha,hb,hl,hu⟩ := search_opt p (Nat.log 12 C)
  refine ⟨ha,(Nat.pow_le_pow_right (by decide : 0<12) hb).trans
    (Nat.pow_log_le_self 12 (by omega)),hl,(hu 0 (by omega)).trans ?_⟩
  have h := Nat.pow_log_le_self 4 (x := p) (by omega)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1<4) p
  have h2 : 2 ≤ Nat.log 4 p := Nat.le_log_of_pow_le (by decide) hp
  have ht := (trial_opt p 0).2.2 (Nat.log 4 p+1) (by omega) (by simpa using hh.le)
  rw [OrderPair.size,show (trial p 0).b = 0 from rfl,pow_zero,mul_one]
  apply le_trans (Nat.pow_le_pow_right (by decide) ht)
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ h

theorem rounding_rate {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∀ p ≥ R, ∀ C ≥ R,
      ((roundOrder p C).size:ℝ) ≤ (1+ε)*p := by
  obtain ⟨R,hR⟩ := dense_product he
  refine ⟨R,fun p hp C hc => ?_⟩
  obtain ⟨a,b,ha,hb,hl,hu⟩ := hR p hp C hc
  apply le_trans _ hu
  apply Nat.cast_le.mpr
  apply le_trans ((search_opt p (Nat.log 12 C)).2.2.2 b (Nat.le_log_of_pow_le (by decide) hb))
  exact Nat.mul_le_mul_right (12^b)
    (Nat.pow_le_pow_right (by decide) ((trial_opt p b).2.2 a ha hl))

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Bin-index programs for systematic codes. The trace table
implementation is a parameter: the guarantees hold independently
of the primitive polynomials or compatible field representations. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Parities := ℕ → Word
def encode (T : ℕ) (p : Parities) (x : Word) := p (wt x / T)

structure Reliable (t T r : ℕ) (p : Parities) : Prop where
  length : ∀ z, (p z).length = r
  test : ∀ z h : ℕ, 1 ≤ h →
    2*(t:ℝ) ≤ (h-1:ℝ)*T + interiorDistance (p z) (p (z+h))

variable {k t T r : ℕ} {p : Parities}

theorem credit_dom (x : Word) : reads x ≤ credit x := by
  cases x <;> simp [reads,credit]

theorem Reliable.systematic (h : Reliable t T r p) (hk : 2 ≤ k) (ht : 1 ≤ T) :
    GoodOn (fun x => x.length = k) t T r (encode T p) := by
  have ha (x y : Word) (hx : x.length = k) (hy : y.length = k)
      (hh : wt x / T < wt y / T) :
      2*t+1 ≤ dpair (x ++ encode T p x) (y ++ encode T p y) := by
    let m := wt y/T - wt x/T
    have hm : 1 ≤ m := by unfold m;omega
    have he : wt x/T + m = wt y/T := by unfold m;omega
    have hv := hx.trans hy.symm
    have hb := bin_gap (d := m-1) hv ht (by omega)
    rw [dist_append hv]
    apply le_trans _ (credit_le _ _ (by rw [diff_len hv]; omega))
    change 2*t+1 ≤ dpair x y + credit (diff (p (wt x/T)) (p (wt y/T)))
    have hc := h.test (wt x/T) m hm
    rw [he,interiorDistance] at hc
    have hh' : 2*t ≤ (m-1)*T + credit (diff (p (wt x/T)) (p (wt y/T))) := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm]
      push_cast
      exact hc.trans (by gcongr;exact credit_dom _)
    omega
  refine ⟨fun _ _ => h.length _,?_⟩
  intro x y hx hy hne
  rcases lt_or_gt_of_ne hne with hu|hu
  · exact ha x y hx hy hu
  rw [dpair_comm]
  exact ha y x hy hx hu

theorem Reliable.bound (h : Reliable t T r p) (hk : 2 ≤ k) (ht : 1 ≤ T) :
    redundancy k t T ≤ r := by
  exact minimum_le ⟨encode T p,h.systematic hk ht⟩

theorem idist_serial {n : ℕ} {f g : ℕ → Word}
    (h : ∀ i < n, (f i).length = (g i).length) :
    ∑ i ∈ range n, interiorDistance (f i) (g i) ≤
      interiorDistance (serial n f) (serial n g) := by
  unfold interiorDistance
  rw [serial_diff h]
  exact serial_lower _ _

theorem idist_append {x y : Word} (h : x.length=y.length) (u v : Word) :
    interiorDistance x y + interiorDistance u v ≤ interiorDistance (x++u) (y++v) := by
  unfold interiorDistance
  rw [diff_append h]
  exact reads_append _ _

def stretch (T : ℕ) (p : Parities) : Parities := fun z => serial T fun _ => p z

theorem Reliable.stretch {s : ℕ} (h : Reliable s 1 r p) (hs : t ≤ s*T) :
    Reliable t T (T*r) (SymbolPairFCC.stretch T p) := by
  constructor
  · intro z
    simp [SymbolPairFCC.stretch,serial_length,h.length]
  intro z m hm
  have ht := h.test z m hm
  have he := idist_serial (n := T) (f := fun _ => p z) (g := fun _ => p (z+m))
    (by intros;rw [h.length,h.length])
  rw [sum_const,card_range,nsmul_eq_mul] at he
  unfold SymbolPairFCC.stretch
  have hc : (t:ℝ) ≤ s*T := by exact_mod_cast hs
  push_cast at ht
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) T)]

structure Library where
  table : ℕ → Tile
  ok : ∀ a ≥ 2, CycleGH (4^a) (table a)

theorem library_exists : Nonempty Library := by
  have ht (a : ℕ) : ∃ A, 2 ≤ a → CycleGH (4^a) A := by
    by_cases ha : 2 ≤ a
    · obtain ⟨A,h⟩ := powers_four ha
      exact ⟨A,fun _ => h⟩
    exact ⟨fun _ _ => black,fun h => (ha h).elim⟩
  choose f hf using ht
  exact ⟨⟨f,hf⟩⟩

def unitBlock (U : Library) (o : OrderPair) (k z : ℕ) :=
  block k (4^o.a) (12^o.b) (U.table o.a) (powerTile twelve 12 o.b) z

def supply (o : OrderPair) := 9*o.size/4
def promise (o : OrderPair) (k : ℕ) := k*supply o - 2*12^o.b
def bitCount (o : OrderPair) (k : ℕ) := 3*k*(o.size-1)

variable {o : OrderPair}

theorem order_min (ho : 2 ≤ o.a) : 16*12^o.b ≤ o.size := by
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<4) ho)

theorem supply_exact (ho : 2 ≤ o.a) : 4*supply o = 9*o.size := by
  have h : 4 ∣ o.size := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right h _)

theorem unit_length (U : Library) (ho : 2 ≤ o.a) (k z : ℕ) :
    (unitBlock U o k z).length = bitCount o k := by
  rw [unitBlock,block_length (U.ok _ ho) (twelve_gh.power _),bitCount,OrderPair.size,
    Nat.mul_comm (12^o.b)]

theorem unit_distance (U : Library) (ho : 2 ≤ o.a) (k : ℕ) {z w : ℕ}
    (hz : z < o.size) (hw : w < o.size) (hne : z ≠ w) :
    (promise o k:ℝ) ≤ interiorDistance (unitBlock U o k z) (unitBlock U o k w) := by
  by_cases hk : k=0
  · simp [promise,hk,interiorDistance,reads_zero]
  have he : 2*12^o.b ≤ k*supply o := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < k by omega))
    have := order_min ho
    have := supply_exact ho
    omega
  have he' : 4*(supply o:ℝ) = 9*(o.size:ℝ) := by exact_mod_cast supply_exact ho
  rw [promise,Nat.cast_sub he,unitBlock,unitBlock]
  unfold OrderPair.size at hz hw
  rw [Nat.mul_comm] at hz hw
  apply le_trans _ (primitive_block (U.ok _ ho) (twelve_gh.power _) (by omega) hz hw hne)
  unfold OrderPair.size at he'
  push_cast at he' ⊢
  linarith [congrArg (fun a : ℝ => (k:ℝ)*a) he']

theorem cost_unit (ho : 2 ≤ o.a) (k : ℕ) :
    (bitCount o k:ℝ) ≤ 4/3*(promise o k:ℝ) + 8/3*(12:ℝ)^o.b - 4/3*promise o k/o.size := by
  have hp : 0 < o.size := by unfold OrderPair.size; positivity
  have he : 4*(supply o:ℝ) = 9*(o.size:ℝ) := by exact_mod_cast supply_exact ho
  have hl : (k:ℝ)*supply o ≤ promise o k + 2*(12:ℝ)^o.b := by
    exact_mod_cast (show k*supply o ≤ promise o k + 2*12^o.b by unfold promise;omega)
  have hu : (promise o k:ℝ) ≤ k*supply o := by exact_mod_cast Nat.sub_le _ _
  have ht : 4/3*(promise o k:ℝ)/o.size ≤ 3*k := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<o.size)).mpr
    linarith [congrArg (fun a : ℝ => (k:ℝ)*a) he]
  rw [bitCount,Nat.cast_mul,Nat.cast_sub hp]
  push_cast
  linarith [congrArg (fun a : ℝ => (k:ℝ)*a) he]

end InfoTheory.PaperProofs.SymbolPairFCC
end
