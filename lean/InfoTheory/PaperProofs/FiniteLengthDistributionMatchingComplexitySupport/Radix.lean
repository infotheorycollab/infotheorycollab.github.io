module

public import Mathlib.Tactic.IntervalCases

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Switches
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds
open Circuits BCircuit Finset

variable {N w m : ℕ}

/-- Replicate an operator family on a shared input. -/
def rowNet (c : Fin m → BCircuit N 1) : BCircuit N m :=
  (wire fun i : Fin m => ⟨i.val,by simp⟩).comp (fanList m c)

theorem rowNet_eval (c : Fin m → BCircuit N 1) (x : Fin N → Bool) (i : Fin m) :
    (rowNet c).eval x i = (c i).eval x 0 := by
  rw [rowNet,comp_eval,wire_eval,fanSingle _ _ i]

theorem rowNet_size (c : Fin m → BCircuit N 1) (B : ℕ) (h : ∀ i, (c i).size ≤ B) :
    (rowNet c).size ≤ m*B := by
  rw [rowNet,comp_size,wire_size,add_zero,fanList_size]
  exact (sum_le_sum (s := univ) fun i _ => h i).trans_eq (by simp)

theorem rowNet_depth (c : Fin m → BCircuit N 1) (D : ℕ) (h : ∀ i, (c i).depth ≤ D) :
    (rowNet c).depth ≤ D := by
  unfold rowNet
  apply (comp_depth_le _ _).trans
  rw [wire_depth,add_zero]
  exact (fanList_depth_le _ _).trans (Finset.sup_le fun i _ => h i)

namespace Radix

abbrev width (N w : ℕ) := N*(w*3)

def index (i : Fin N) (j : Fin w) (b : Fin 3) : Fin (width N w) :=
  finProdFinEquiv (i,finProdFinEquiv (j,b))

def digit (x : Fin 3 → Bool) := (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat

theorem digit_lt (x : Fin 3 → Bool) : digit x < 8 := by
  unfold digit
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

theorem digit_test {n : ℕ} (hn : n < 8) :
    digit (fun b => n.testBit b) = n := by
  interval_cases n <;> decide

def digits (x : Fin (width N w) → Bool) (i : Fin N) (j : ℕ) :=
  if hj : j < w then digit (fun b => x (index i ⟨j,hj⟩ b)) else 0

theorem digits_lt (x : Fin (width N w) → Bool) (i : Fin N) (j : ℕ) :
    digits x i j < 8 := by unfold digits; split; exact digit_lt _; decide

/-- Two redundant radix-four operands. Each output digit uses the three
bits in each of the current and preceding digits of both operands. -/
def merge (f g : ℕ → ℕ) (j : ℕ) : ℕ :=
  (f j+g j)%4 + if j = 0 then 0 else (f (j-1)+g (j-1))/4

def val (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, 4^j * f j

theorem merge_val (f g : ℕ → ℕ) (n : ℕ) :
    val (merge f g) n + 4^n * (if n = 0 then 0 else (f (n-1)+g (n-1))/4) =
      val f n + val g n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have hh := congrArg (fun y => 4^n*y) (Nat.mod_add_div (f n+g n) 4)
    unfold val at *
    simp only [sum_range_succ, Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
    unfold merge at *
    linarith

theorem val_agree {f g : ℕ → ℕ} (h : ∀ i < w, f i = g i) :
    val f w = val g w := sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

theorem counted {f g z : ℕ → ℕ} (h : ∀ i < w, z i = merge f g i)
    (hl : val f w + val g w < 4^w) : val z w = val f w + val g w := by
  rw [val_agree h]
  have he := merge_val f g w
  suffices (if w = 0 then 0 else (f (w-1)+g (w-1))/4) = 0 by
    simpa [this] using he
  by_contra! h₀
  have h₁ := Nat.mul_le_mul_left (4^w) (Nat.one_le_iff_ne_zero.mpr h₀)
  omega

def before (j : Fin w) : Fin w := ⟨j.val-1,by omega⟩
def back (i : Fin N) (s : ℕ) : Fin N := ⟨i.val-s,by omega⟩

def localWire (s : ℕ) (i : Fin N) (j : Fin w) (k : Fin 12) : Fin (width N w) :=
  let rc : Fin 4 × Fin 3 := finProdFinEquiv.symm k
  index (if rc.1.val % 2 = 0 then i else back i s)
    (if rc.1.val < 2 then j else before j) rc.2

def localOp (s : ℕ) (i : Fin N) (j : Fin w) (b : Fin 3)
    (x : Fin 12 → Bool) : Fin 1 → Bool :=
  let d := fun r : Fin 4 => digit (fun u => x (finProdFinEquiv (r,u)))
  let a := d 0 + if s ≤ i.val then d 1 else 0
  let c := d 2 + if s ≤ i.val then d 3 else 0
  fun _ => (a%4 + if j.val = 0 then 0 else c/4).testBit b

def slice (s : ℕ) (i : Fin N) (j : Fin w) (b : Fin 3) :=
  (ofFunc (localOp s i j b)).comp (wire (localWire s i j))

def layer (N w s : ℕ) : BCircuit (width N w) (width N w) :=
  rowNet fun u =>
    let ij : Fin N × Fin (w*3) := finProdFinEquiv.symm u
    let jb : Fin w × Fin 3 := finProdFinEquiv.symm ij.2
    slice s ij.1 jb.1 jb.2

set_option maxRecDepth 4096 in
theorem layer_bounds (N w s : ℕ) :
    (layer N w s).size ≤ width N w * (5*1*2^12) ∧ (layer N w s).depth ≤ 36 := by
  constructor
  · apply rowNet_size
    intro i
    simp only [slice,comp_size,wire_size,zero_add]
    exact ofFunc_size_le _
  · apply rowNet_depth
    intro i
    apply (comp_depth_le _ _).trans
    rw [wire_depth,zero_add]
    exact ofFunc_depth_le _

def other (s : ℕ) (x : Fin (width N w) → Bool) (i : Fin N) (j : ℕ) : ℕ :=
  if s ≤ i.val then digits x (back i s) j else 0

theorem layer_eval (s : ℕ) (x : Fin (width N w) → Bool)
    (i : Fin N) (j : Fin w) (b : Fin 3) :
    (layer N w s).eval x (index i j b) =
      (merge (digits x i) (other s x i) j).testBit b := by
  rw [layer,rowNet_eval]
  simp only [index,Equiv.symm_apply_apply,slice,comp_eval,ofFunc_eval,localOp]
  have hw : j.val-1 < w := by omega
  simp only [wire_eval,localWire,Equiv.symm_apply_apply,Fin.val_zero,Fin.val_one,
    show (2:Fin 4).val = 2 from rfl,show (3:Fin 4).val = 3 from rfl,
    merge,other,digits,dite_eq_left j.isLt,dite_eq_left hw]
  rfl

theorem layer_digits (s : ℕ) (x : Fin (width N w) → Bool)
    (i : Fin N) (j : ℕ) (hj : j < w) :
    digits ((layer N w s).eval x) i j = merge (digits x i) (other s x i) j := by
  rw [digits,dite_eq_left hj]
  simp only [layer_eval]
  apply digit_test
  have hg : other s x i (j-1) < 8 := by unfold other; split; exact digits_lt _ _ _; decide
  unfold merge
  split <;> have := digits_lt x i (j-1) <;> omega

def chain (N w : ℕ) (s : ℕ → ℕ) : ℕ → BCircuit (width N w) (width N w)
  | 0 => BCircuit.id _
  | r+1 => (layer N w (s r)).comp (chain N w s r)

theorem chain_bounds (N w : ℕ) (s : ℕ → ℕ) (r : ℕ) :
    (chain N w s r).size ≤ r*(width N w * (5*1*2^12)) ∧
    (chain N w s r).depth ≤ r*36 := by
  induction r with
  | zero => simp [chain,BCircuit.id]
  | succ r ih =>
    rw [chain,comp_size,Nat.succ_mul, Nat.succ_mul r 36]
    exact ⟨Nat.add_le_add ih.1 (layer_bounds _ _ _).1,
      (comp_depth_le _ _).trans (Nat.add_le_add ih.2 (layer_bounds _ _ _).2)⟩

theorem id_eval (x : Fin N → Bool) : (BCircuit.id N).eval x = x := by
  funext i; simp [BCircuit.id]

/-- A stride at least N is a carry-normalization pass. After r such
steps all digits below r are canonical, and no overflow occurs. -/
theorem normalize (x : Fin (width N w) → Bool) (i : Fin N)
    (hx : val (digits x i) w < 4^w) (r : ℕ) :
    let y := (chain N w (fun _ => N) r).eval x
    val (digits y i) w = val (digits x i) w ∧ ∀ j < r, j < w → digits y i j < 4 := by
  induction r with
  | zero => simp [chain,id_eval]
  | succ r ih =>
    let y := (chain N w (fun _ => N) r).eval x
    have hz (j : ℕ) : other N y i j = 0 := by simp [other,not_le.mpr i.isLt]
    have ho : val (other N y i) w = 0 := by simp [val,hz]
    have hv : val (digits y i) w = val (digits x i) w := ih.1
    simp only [chain,comp_eval]
    constructor
    · rw [counted (layer_digits N y i) (by rw [ho,hv];omega),ho,hv,add_zero]
    · intro j hj hw
      rw [layer_digits _ _ _ _ hw,merge,hz,hz]
      by_cases he : j = 0
      · simp [he]; omega
      · have hh : digits y i (j-1) < 4 := ih.2 _ (by omega) (by omega)
        unfold y at hh
        simp only [ite_eq_right he,add_zero,Nat.div_eq_of_lt hh]
        omega

def count (x : Fin N → Bool) (k : ℕ) :=
  ∑ j ∈ range k, if h : j < N then (x ⟨j,h⟩).toNat else 0

theorem count_le (x : Fin N → Bool) (k : ℕ) : count x k ≤ k := by
  have h (j : ℕ) : (if h : j < N then (x ⟨j,h⟩).toNat else 0) ≤ 1 := by
    split
    · exact Bool.toNat_le _
    · decide
  exact (sum_le_sum (s := range k) (fun j _ => h j)).trans_eq (by simp)

theorem count_mono (x : Fin N → Bool) : Monotone (count x) := by
  intro i j hij
  exact sum_le_sum_of_subset (range_mono hij)

def initBit (i : Fin N) (j : Fin w) (b : Fin 3) : BCircuit N 1 :=
  if j.val = 0 ∧ b.val = 0 ∧ 0 < i.val then
    wire fun _ => back i 1
  else constVec N (fun _ => false)

def init (N w : ℕ) : BCircuit N (width N w) :=
  rowNet fun u =>
    let ij : Fin N × Fin (w*3) := finProdFinEquiv.symm u
    let jb : Fin w × Fin 3 := finProdFinEquiv.symm ij.2
    initBit ij.1 jb.1 jb.2

theorem init_bounds (N w : ℕ) :
    (init N w).size ≤ width N w ∧ (init N w).depth ≤ 0 := by
  constructor
  · simpa only [init,mul_one] using (rowNet_size (m := width N w) (N := N) (fun u =>
      let ij : Fin N × Fin (w*3) := finProdFinEquiv.symm u
      let jb : Fin w × Fin 3 := finProdFinEquiv.symm ij.2
      initBit ij.1 jb.1 jb.2) 1 (by intro u; dsimp only [initBit]; split <;> simp))
  · apply rowNet_depth
    intro u
    dsimp only [initBit]
    split <;> simp

theorem init_eval (x : Fin N → Bool) (i : Fin N) (hw : 0 < w) :
    val (digits ((init N w).eval x) i) w = count x i - count x (i.val-1) := by
  have hd (j : ℕ) (hj : j < w) :
      digits ((init N w).eval x) i j =
        if j = 0 ∧ 0 < i.val then (x (back i 1)).toNat else 0 := by
    rw [digits,dite_eq_left hj]
    simp only [digit, init, rowNet_eval,index,Equiv.symm_apply_apply,initBit]
    by_cases h : j = 0 <;> by_cases hi : 0 < i.val <;> simp [h,hi]
  unfold val
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hw)]
  · rw [hd _ hw,pow_zero,one_mul]
    by_cases hi : 0 < i.val
    · have hs : count x i = count x (i.val-1) + (x (back i 1)).toNat := by
        conv => lhs; rw [← Nat.sub_add_cancel hi]
        unfold count
        rw [sum_range_succ,dite_eq_left (by omega)]
        rfl
      simp [hi,hs]
    · simp [show i.val = 0 by omega]
  · intro j hj h
    rw [hd j (mem_range.mp hj),ite_eq_right (by simp [h]),mul_zero]

theorem partial_counts (x : Fin N → Bool) (i : Fin N) (hw : 0 < w)
    (hN : N ≤ 4^w) (t : ℕ) :
    let y := (chain N w (fun j => 2^j) t).eval ((init N w).eval x)
    val (digits y i) w = count x i - count x (i.val-2^t) := by
  induction t generalizing i with
  | zero => simp only [chain,id_eval,pow_zero,init_eval x i hw]
  | succ t ih =>
    let y := (chain N w (fun j => 2^j) t).eval ((init N w).eval x)
    have h₁ : val (digits y i) w = count x i - count x (i.val-2^t) := ih i
    have h₂ : val (other (2^t) y i) w = count x (i.val-2^t)-count x (i.val-2^(t+1)) := by
      by_cases h : 2^t ≤ i.val
      · have he : other (2^t) y i = digits y (back i (2^t)) :=
          funext fun j => by simp only [other,ite_eq_left h]
        rw [he]
        simpa only [back,Nat.sub_sub,pow_succ,mul_two] using ih (back i (2^t))
      · have h' : i.val-2^(t+1) = 0 := by rw [pow_succ];omega
        simp [val,other,h,h',show i.val-2^t=0 by omega]
    have he : val (digits y i) w + val (other (2^t) y i) w =
        count x i - count x (i.val-2^(t+1)) := by
      have ha := count_mono x (Nat.sub_le i.val (2^t))
      have hb := count_mono x (show i.val-2^(t+1) ≤ i.val-2^t by rw [pow_succ];omega)
      omega
    have hl := count_le x i.val
    simp only [chain,comp_eval]
    exact (counted (layer_digits (2^t) y i) (by omega)).trans he

theorem canonical_lt (f : ℕ → ℕ) (h : ∀ i < w, f i < 4) : val f w < 4^w := by
  induction w with
  | zero => simp [val]
  | succ w ih =>
    have hl := ih (fun i hi => h i (by omega))
    have hh := Nat.mul_le_mul_left (4^w) (show f w ≤ 3 from Nat.le_of_lt_succ (h w (by omega)))
    unfold val at *
    rw [sum_range_succ,pow_succ]
    omega

theorem canonical_bit (f : ℕ → ℕ) (h : ∀ i < w, f i < 4) (t : ℕ) (ht : t < 2*w) :
    (val f w).testBit t = (f (t/2)).testBit (t%2) := by
  induction w with
  | zero => omega
  | succ w ih =>
    have h' : ∀ i < w, f i < 4 := fun i hi => h i (by omega)
    have he : 4^w = 2^(2*w) := by rw [pow_mul];rfl
    have hl : val f w < 2^(2*w) := (canonical_lt f h').trans_eq he
    rw [show val f (w+1) = 2^(2*w)*f w+val f w by
      unfold val;rw [sum_range_succ,he,add_comm], Nat.testBit_two_pow_mul_add _ hl]
    split
    · exact ih h' (by omega)
    · rw [show t/2 = w by omega,show t-2*w = t%2 by omega]

theorem digit_bit (x : Fin 3 → Bool) (t : ℕ) (ht : t < 3) :
    (digit x).testBit t = x ⟨t,ht⟩ := by
  unfold digit
  interval_cases t
  · change _ = x 0
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  · change _ = x 1
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  · change _ = x 2
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

def scan (N w L : ℕ) : BCircuit N (width N w) :=
  (chain N w (fun _ => N) w).comp ((chain N w (fun j => 2^j) L).comp (init N w))

def field (i : Fin N) (t : ℕ) (ht : t < 2*w) : Fin (width N w) :=
  index i ⟨t/2,by omega⟩ ⟨t%2,by omega⟩

theorem scan_bounds (N w L : ℕ) :
    (scan N w L).size ≤ width N w + (L+w)*(width N w*(5*1*2^12)) ∧
    (scan N w L).depth ≤ (L+w)*36 := by
  have h₁ := chain_bounds N w (fun _ => N) w
  have h₂ := chain_bounds N w (fun j => 2^j) L
  have hi := init_bounds N w
  unfold scan
  rw [comp_size,comp_size]
  constructor
  · rw [add_mul,← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add hi.1 h₂.1) h₁.1
  · apply (comp_depth_le _ _).trans
    rw [add_mul]
    exact Nat.add_le_add ((comp_depth_le _ _).trans ((Nat.add_le_add hi.2 h₂.2).trans
      (by rw [zero_add]))) h₁.2

theorem scan_eval (x : Fin N → Bool) (i : Fin N) (hw : 0 < w)
    (hN : N ≤ 4^w) {L : ℕ} (hL : N ≤ 2^L)
    (t : ℕ) (ht : t < 2*w) :
    (scan N w L).eval x (field i t ht) = (count x i).testBit t := by
  let y := (chain N w (fun j => 2^j) L).eval ((init N w).eval x)
  let z := (chain N w (fun _ => N) w).eval y
  have h₁ : val (digits y i) w = count x i := by
    have h₀ : count x 0 = 0 := by simp [count]
    simpa only [Nat.sub_eq_zero_of_le (i.isLt.le.trans hL),h₀,Nat.sub_zero] using
      partial_counts x i hw hN L
  have hv : val (digits y i) w < 4^w := by rw [h₁]; exact (count_le _ _).trans_lt (i.isLt.trans_le hN)
  obtain ⟨he,hc⟩ := normalize y i hv w
  rw [scan,comp_eval,comp_eval,← h₁,← he,canonical_bit _ (fun j hj => hc j hj hj) _ ht]
  rw [digits,dite_eq_left (show t/2 < w by omega),digit_bit _ _ (by omega)]
  rfl

theorem active_rank {s : Fin m → Fin N} (hs : StrictMono s) (x : Fin N → Bool)
    (hx : ∀ i, x i = true ↔ ∃ r, s r = i) (r : Fin m) :
    count x (s r) = r.val := by
  let f (j : ℕ) := if h : j < N then (x ⟨j,h⟩).toNat else 0
  let T := (range (s r).val).filter (fun j => f j = 1)
  have he : count x (s r) = ∑ j ∈ T, (1:ℕ) := by
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun j hj => ?_
    have h := (mem_range.mp hj).trans (s r).isLt
    unfold f
    rw [dite_eq_left h]
    cases x ⟨j,h⟩ <;> simp
  rw [he,sum_const,nsmul_eq_mul,mul_one]
  let g (j : Fin r.val) := (s ⟨j.val,j.isLt.trans r.isLt⟩).val
  have hmem (j : Fin r.val) : g j ∈ T := by
    let u : Fin m := ⟨j.val,j.isLt.trans r.isLt⟩
    refine mem_filter.mpr ⟨mem_range.mpr (hs (show u < r from j.isLt)),?_⟩
    change f (s u).val = 1
    simp [f,(hx (s u)).mpr ⟨u,rfl⟩]
  have hbij : T.card = (univ : Finset (Fin r.val)).card := by
    symm
    refine card_bij (fun j _ => g j) (fun j _ => hmem j) ?_ ?_
    · intro i _ j _ h
      exact Fin.ext (congrArg (@Fin.val m) (hs.injective (Fin.ext h)))
    · intro j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      have h := mem_range.mp h₁
      have hv := h.trans (s r).isLt
      simp [f,hv,hx] at h₂
      obtain ⟨u,hu⟩ := h₂
      have hl : u < r := hs.lt_iff_lt.mp (by rw [hu];exact h)
      exact ⟨⟨u.val,hl⟩,mem_univ _,congrArg Fin.val hu⟩
  simpa using hbij

end Radix

theorem offset_eq (i : Fin N) (j : Fin w) : offset i j = finProdFinEquiv (i,j) := by
  apply Fin.ext
  change i.val*w+j.val = j.val+w*i.val
  ring

namespace Scatter
open Radix
variable {L : ℕ}

abbrev ext (w L : ℕ) := w + L + L
abbrev rankSize (L : ℕ) := width (2^L) (L+1)
abbrev inSize (w L : ℕ) := 2^L*w + rankSize L

def data (L : ℕ) (a : Fin w) : Fin (ext w L) := ⟨a.val,by unfold ext;omega⟩

def src (a : Fin w) (L t : ℕ) : Fin (ext w L) :=
  if h : t < L then ⟨w+t, by unfold ext;omega⟩ else data L a

def dst (a : Fin w) (L t : ℕ) : Fin (ext w L) :=
  if h : t < L then ⟨w+L+t, by unfold ext;omega⟩ else data L a

def activity (L : ℕ) (a : Fin w) := wire fun i : Fin (2^L) => offset i a

def prepare (L : ℕ) (a : Fin w) : BCircuit (2^L*w) (inSize w L) :=
  (BCircuit.id _).fan ((scan (2^L) (L+1) L).comp (activity L a))

theorem prepare_data (L : ℕ) (a : Fin w) (x : Fin (2^L*w) → Bool)
    (i : Fin (2^L)) (j : Fin w) :
    (prepare L a).eval x ((offset i j).castAdd (rankSize L)) = x (offset i j) := by
  rw [prepare,fan_eval_left _ _ _ _ (by simp),id_eval]
  rfl

theorem prepare_rank (L : ℕ) (a : Fin w) (x : Fin (2^L*w) → Bool)
    (i : Fin (2^L)) (t : ℕ) (ht : t < L) :
    (prepare L a).eval x (Fin.natAdd (2^L*w)
      (field (w := L+1) i t (by omega))) =
    (count ((activity L a).eval x) i).testBit t := by
  rw [prepare,fan_eval_right _ _ _ _ (by simp [Fin.natAdd]),comp_eval]
  have h : 2^L ≤ 4^(L+1) := by
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [Fin.natAdd,Nat.add_sub_cancel_left,Fin.eta]
  exact scan_eval _ i (by omega) h le_rfl t (by omega)

def xorOp (c : Option Bool) (x : Fin 2 → Bool) : Fin 1 → Bool :=
  fun _ => c.getD (x 0) ^^ x 1

def tag (addr : ℕ → Fin w) (i : Fin (2^L)) (t : ℕ) (ht : t < L)
    (c : Option Bool) : BCircuit (inSize w L) 1 :=
  (ofFunc (xorOp c)).comp (wire fun u : Fin 2 =>
    if u.val = 0 then (offset i (addr t)).castAdd (rankSize L)
    else Fin.natAdd (2^L*w) (field (w := L+1) i t (by omega)))

def emitBit (addr : ℕ → Fin w) (i : Fin (2^L)) (j : Fin (ext w L)) :
    BCircuit (inSize w L) 1 :=
  if h : j.val < w then
    wire fun _ => (offset i ⟨j.val,h⟩).castAdd (rankSize L)
  else if h' : j.val < w+L then
    tag addr i (j.val-w) (by omega) (some (i.val.testBit (j.val-w)))
  else tag addr i (j.val-(w+L)) (by have := j.isLt; unfold ext at this; omega) none

def emit (L : ℕ) (addr : ℕ → Fin w) : BCircuit (inSize w L) (2^L*ext w L) :=
  rowNet fun u =>
    let ij : Fin (2^L) × Fin (ext w L) := finProdFinEquiv.symm u
    emitBit addr ij.1 ij.2

def encoded (L : ℕ) (a : Fin w) (addr : ℕ → Fin w) := (emit L addr).comp (prepare L a)

theorem tag_eval (a : Fin w) (addr : ℕ → Fin w) (i : Fin (2^L)) (t : ℕ) (ht : t < L)
    (c : Option Bool) (x : Fin (2^L*w) → Bool) :
    (tag addr i t ht c).eval ((prepare L a).eval x) 0 =
      (c.getD (x (offset i (addr t))) ^^ (count ((activity L a).eval x) i).testBit t) := by
  rw [tag,comp_eval,ofFunc_eval]
  simp only [xorOp,wire_eval,Fin.val_zero,Fin.val_one,↓reduceIte,one_ne_zero,
    prepare_data,prepare_rank L a x i t ht]

theorem encoded_bits (a : Fin w) (addr : ℕ → Fin w) (i : Fin (2^L)) (x : Fin (2^L*w) → Bool) :
    let v := (encoded L a addr).eval x
    let r := count ((activity L a).eval x) i
    (∀ j, v (offset i (data L j)) = x (offset i j)) ∧
    (∀ t, t < L → v (offset i (src a L t)) = (i.val.testBit t ^^ r.testBit t)) ∧
    (∀ t, t < L → v (offset i (dst a L t)) = (x (offset i (addr t)) ^^ r.testBit t)) := by
  have hh (j : Fin (ext w L)) :
      (encoded L a addr).eval x (offset i j) =
        (emitBit addr i j).eval ((prepare L a).eval x) 0 := by
    rw [encoded,comp_eval,emit,rowNet_eval,offset_eq]
    simp only [Equiv.symm_apply_apply]
  intro v r
  refine ⟨?_,?_,?_⟩
  · intro j
    unfold v
    rw [hh,emitBit,dite_eq_left (show (data L j).val < w from j.isLt),wire_eval]
    exact prepare_data _ _ _ _ _
  · intro t ht
    unfold v
    rw [hh]
    simp only [src,dite_eq_left ht,emitBit,dite_eq_right (show ¬w+t < w by omega),
      dite_eq_left (show w+t < w+L by omega),Nat.add_sub_cancel_left]
    exact tag_eval a addr i t ht _ x
  · intro t ht
    unfold v
    rw [hh]
    simp only [dst,dite_eq_left ht,emitBit,dite_eq_right (show ¬w+L+t < w by omega),
      dite_eq_right (show ¬w+L+t < w+L by omega),Nat.add_sub_cancel_left]
    exact tag_eval a addr i t ht _ x

theorem emitBit_bounds (addr : ℕ → Fin w) (i : Fin (2^L)) (j : Fin (ext w L)) :
    (emitBit addr i j).size ≤ 20 ∧ (emitBit addr i j).depth ≤ 6 := by
  unfold emitBit
  split
  · simp
  split <;> constructor
  all_goals first
    | rw [tag,comp_size,wire_size,zero_add]; exact ofFunc_size_le _
    | unfold tag; apply (comp_depth_le _ _).trans; rw [wire_depth,zero_add]; exact ofFunc_depth_le _

def cost (w L : ℕ) :=
  rankSize L + (L+(L+1))*(rankSize L*(5*1*2^12)) + (2^L*ext w L)*20

theorem encoded_bounds (L : ℕ) (a : Fin w) (addr : ℕ → Fin w) :
    (encoded L a addr).size ≤ cost w L ∧ (encoded L a addr).depth ≤ (L+(L+1))*36+6 := by
  obtain ⟨h₁,h₂⟩ := scan_bounds (2^L) (L+1) L
  constructor
  · rw [encoded,comp_size]
    apply Nat.add_le_add
    · simp only [prepare,fan_size,BCircuit.id,activity,wire_size,comp_size,zero_add]
      exact h₁
    · apply rowNet_size
      exact fun _ => (emitBit_bounds _ _ _).1
  · unfold encoded
    apply (comp_depth_le _ _).trans
    apply Nat.add_le_add
    · unfold prepare
      apply (fan_depth_le _ _).trans
      simp only [BCircuit.id,wire_depth,zero_max]
      apply (comp_depth_le _ _).trans
      rw [activity,wire_depth,zero_add]
      exact h₂
    · apply rowNet_depth
      exact fun _ => (emitBit_bounds _ _ _).2

def strip (w L : ℕ) : BCircuit (2^L*ext w L) (2^L*w) :=
  wire fun u =>
    let ij : Fin (2^L) × Fin w := finProdFinEquiv.symm u
    offset ij.1 (data L ij.2)

/-- One circuit takes the activity flags, ordinary destination addresses
and payloads. All exclusive ranks and switch tags are computed internally.
The bounds include every bit of both extra headers. -/
theorem scatter (L : ℕ) (a : Fin w) (addr : ℕ → Fin w) :
    ∃ c : BCircuit (2^L*w) (2^L*w),
      c.size ≤ cost w L + 2*L*(2^L*80+4*2^L*ext w L) ∧
      c.depth ≤ 102*L+42 ∧
      ∀ (m : ℕ) (s d : Fin m → Fin (2^L)), StrictMono s → StrictMono d →
      ∀ x : Fin (2^L*w) → Bool,
        (∀ i, x (offset i a) = true ↔ ∃ r, s r = i) →
        (∀ r t, t < L → x (offset (s r) (addr t)) = (d r).val.testBit t) →
        ∀ r j, c.eval x (offset (d r) j) = x (offset (s r) j) := by
  obtain ⟨net,hsize,hdepth,heval⟩ := dynamic_pair L (data L a) (src a L) (dst a L)
  obtain ⟨h₁,h₂⟩ := encoded_bounds L a addr
  refine ⟨(strip w L).comp (net.comp (encoded L a addr)),?_,?_,?_⟩
  · rw [comp_size,comp_size,strip,wire_size,add_zero]
    exact Nat.add_le_add h₁ hsize
  · apply (comp_depth_le _ _).trans
    rw [strip,wire_depth,add_zero]
    exact (comp_depth_le _ _).trans (by omega)
  intro m s d hs hd x hx haddr
  have hm : m ≤ 2^L := by
    simpa using Fintype.card_le_of_injective s hs.injective
  let v := (encoded L a addr).eval x
  let z := fun r j => v (offset (s r) j)
  have hp : Placed (data L a) s z v := by
    refine ⟨fun i => ?_,fun _ _ => rfl⟩
    dsimp only [v]
    rw [(encoded_bits a addr i x).1 a,hx]
  have hr (r) := active_rank hs ((activity L a).eval x)
    (by intro i; rw [activity,wire_eval];exact hx i) r
  have h : Placed (data L a) d z (net.eval v) := by
    apply heval m hm s d hs hd z v hp
    · intro r t ht
      exact ((encoded_bits a addr (s r) x).2.1 t ht).trans (by rw [hr r])
    · intro r t ht
      exact ((encoded_bits a addr (s r) x).2.2 t ht).trans (by rw [hr r,haddr r t ht])
  intro r j
  rw [comp_eval,comp_eval,strip,wire_eval,offset_eq (d r) j]
  simp only [Equiv.symm_apply_apply]
  exact (h.payload r (data L j)).trans ((encoded_bits a addr (s r) x).1 j)

end Scatter
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds
