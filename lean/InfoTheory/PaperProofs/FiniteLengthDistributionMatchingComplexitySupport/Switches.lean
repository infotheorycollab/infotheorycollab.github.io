module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Routing

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds
open Circuits BCircuit Finset

variable {N w m L : ℕ}

def swapBit (x : Fin 4 → Bool) : Fin 1 → Bool :=
  fun _ => (x 0 && x 1) || (x 2 && x 3)

/-- Two candidate inputs contribute an activity bit and the request to
cross the switch. A crossing by either live packet swaps the pair. -/
def switchBit (p : Fin N → Fin N) (a b : Fin w)
    (x : Fin (N*w) → Bool) (i : Fin N) :=
  (x (offset i a) && x (offset i b)) ||
  (x (offset (p i) a) && x (offset (p i) b))

def controls (p : Fin N → Fin N) (a b : Fin w) : BCircuit (N*w) N :=
  let gate (i : Fin N) : BCircuit (N*w) 1 :=
    (ofFunc swapBit).comp (wire fun j : Fin 4 =>
      match j.val with
      | 0 => offset i a
      | 1 => offset i b
      | 2 => offset (p i) a
      | _ => offset (p i) b)
  (wire fun i : Fin N => ⟨i.val,by simp⟩).comp (fanList N gate)

theorem controls_eval (p : Fin N → Fin N) (a b : Fin w)
    (x : Fin (N*w) → Bool) (i : Fin N) :
    (controls p a b).eval x i = switchBit p a b x i := by
  unfold controls
  rw [comp_eval,wire_eval,fanSingle _ _ i,comp_eval,ofFunc_eval]
  simp only [swapBit,wire_eval,Fin.val_zero,Fin.val_one,
    show (2:Fin 4).val = 2 from rfl,show (3:Fin 4).val = 3 from rfl]
  rfl

theorem controls_size (p : Fin N → Fin N) (a b : Fin w) :
    (controls p a b).size ≤ N*80 := by
  simp only [controls,comp_size,wire_size,zero_add,add_zero,fanList_size,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (ofFunc_size_le swapBit)

theorem controls_depth (p : Fin N → Fin N) (a b : Fin w) :
    (controls p a b).depth ≤ 12 := by
  unfold controls
  apply (comp_depth_le _ _).trans
  rw [wire_depth,add_zero]
  refine (fanList_depth_le _ _).trans (Finset.sup_le fun i _ => ?_)
  apply (comp_depth_le _ _).trans
  rw [wire_depth,zero_add]
  exact ofFunc_depth_le swapBit

def switch (p : Fin N → Fin N) (a b : Fin w) :=
  (omegaStage N w p).comp ((controls p a b).fan (BCircuit.id (N*w)))

theorem switch_size (p : Fin N → Fin N) (a b : Fin w) :
    (switch p a b).size ≤ N*80+4*N*w := by
  rw [switch,comp_size,omegaStage_size,fan_size]
  simp only [BCircuit.id,wire_size,add_zero]
  exact Nat.add_le_add_right (controls_size p a b) _

theorem switch_depth (p : Fin N → Fin N) (a b : Fin w) : (switch p a b).depth ≤ 15 := by
  unfold switch
  refine (comp_depth_le _ _).trans (Nat.add_le_add ?_ (omegaStage_depth_le N w p))
  refine (fan_depth_le _ _).trans ?_
  simp only [BCircuit.id,wire_depth,_root_.max_zero]
  exact controls_depth p a b

def mate (p : Fin N → Fin N) (a b : Fin w) (x : Fin (N*w) → Bool) (i : Fin N) :=
  if switchBit p a b x i then p i else i

theorem switch_eval (p : Fin N → Fin N) (a b : Fin w)
    (x : Fin (N*w) → Bool) (i : Fin N) (j : Fin w) :
    (switch p a b).eval x (offset i j) = x (offset (mate p a b x i) j) := by
  rw [switch,comp_eval,stage_eval,fan_eval_left _ _ _ _ (by simp),
    fan_eval_right _ _ _ _ (by simp [Fin.natAdd]),
    fan_eval_right _ _ _ _ (by simp [Fin.natAdd])]
  simp [BCircuit.id,Fin.natAdd,controls_eval,mate]
  split <;> rfl

theorem mate_inv {p : Fin N → Fin N} (hp : Function.Involutive p) (a b : Fin w)
    (x : Fin (N*w) → Bool) : Function.Involutive (mate p a b x) := by
  intro i
  have h : switchBit p a b x (p i) = switchBit p a b x i := by
    unfold switchBit
    rw [hp i,Bool.or_comm]
  unfold mate
  by_cases he : switchBit p a b x i = true <;> simp [he,h,hp i]

/-- All packet bits are read at the indicated slot. Empty slots are only
constrained at the activity bit. -/
structure Placed (a : Fin w) (s : Fin m → Fin N) (z : Fin m → Fin w → Bool)
    (x : Fin (N*w) → Bool) : Prop where
  active : ∀ i, x (offset i a) = true ↔ ∃ r, s r = i
  payload : ∀ r j, x (offset (s r) j) = z r j

theorem mate_route {p : Fin N → Fin N} (hp : Function.Involutive p) {a b : Fin w}
    {s d : Fin m → Fin N} {z : Fin m → Fin w → Bool} {x : Fin (N*w) → Bool}
    (hx : Placed a s z x) (hd : Function.Injective d)
    (hr : ∀ r, (if z r b then p (s r) else s r) = d r) (r : Fin m) :
    mate p a b x (s r) = d r := by
  have h₀ := (hx.active (s r)).mpr ⟨r,rfl⟩
  unfold mate switchBit
  rw [h₀,hx.payload r b]
  have h := hr r
  cases he : z r b with
  | true => simpa [he] using h
  | false =>
    simp only [he,Bool.false_eq_true,ite_false] at h
    by_cases hc : x (offset (p (s r)) a) = true
    · obtain ⟨t,ht⟩ := (hx.active _).mp hc
      have h₁ : x (offset (p (s r)) b) = false := by
        rw [← ht,hx.payload]
        cases hh : z t b with
        | false => rfl
        | true =>
          have h₂ := hr t
          simp only [hh,ite_true,ht,hp (s r)] at h₂
          have := hd (h₂.symm.trans h)
          subst t
          simp [he] at hh
      simp [h₁,← h]
    · simp [hc,← h]

theorem switch_route {p : Fin N → Fin N} (hp : Function.Involutive p) {a b : Fin w}
    {s d : Fin m → Fin N} {z : Fin m → Fin w → Bool} {x : Fin (N*w) → Bool}
    (hx : Placed a s z x) (hd : Function.Injective d)
    (hr : ∀ r, (if z r b then p (s r) else s r) = d r) :
    Placed a d z ((switch p a b).eval x) := by
  have h := mate_route hp hx hd hr
  have hi := mate_inv hp a b x
  constructor
  · intro i
    rw [switch_eval,hx.active]
    exact exists_congr fun r => by rw [← h r,hi.eq_iff]
  · intro r j
    rw [switch_eval,← h r,hi (s r),hx.payload]

def butterfly (p : ℕ → Fin N → Fin N) (a : Fin w) (b : ℕ → Fin w) :
    ℕ → BCircuit (N*w) (N*w)
  | 0 => BCircuit.id _
  | t+1 => (switch (p t) a (b t)).comp (butterfly p a b t)

theorem butterfly_bounds (p : ℕ → Fin N → Fin N) (a : Fin w) (b : ℕ → Fin w) (L : ℕ) :
    (butterfly p a b L).size ≤ L*(N*80+4*N*w) ∧
    (butterfly p a b L).depth ≤ L*15 := by
  induction L with
  | zero => simp [butterfly,BCircuit.id]
  | succ t ih =>
    rw [butterfly,comp_size,Nat.succ_mul,Nat.succ_mul t 15]
    exact ⟨Nat.add_le_add ih.1 (switch_size _ _ _),
      (comp_depth_le _ _).trans (Nat.add_le_add ih.2 (switch_depth _ _ _))⟩

theorem butterfly_eval {p : ℕ → Fin N → Fin N} (hp : ∀ t, Function.Involutive (p t))
    {a : Fin w} {b : ℕ → Fin w} {z : Fin m → Fin w → Bool} {x : Fin (N*w) → Bool}
    (s : ℕ → Fin m → Fin N) (hs : ∀ t, Function.Injective (s t))
    (hx : Placed a (s 0) z x)
    (h : ∀ t, t < L → ∀ r, (if z r (b t) then p t (s t r) else s t r) = s (t+1) r) :
    Placed a (s L) z ((butterfly p a b L).eval x) := by
  induction L with
  | zero =>
    have he : (butterfly p a b 0).eval x = x := by
      funext i; simp [butterfly,BCircuit.id]
    rw [he]; exact hx
  | succ t ih =>
    rw [butterfly,comp_eval]
    exact switch_route (hp t) (ih (fun i hi => h i (by omega))) (hs _) (h t (by omega))

theorem mix_switch (s r : Fin (2^L)) {t : ℕ} (ht : t < L) :
    (if (s.val.testBit t ^^ r.val.testBit t) then toggle L t (mix s r t)
     else mix s r t) = mix s r (t+1) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  split
  · next h =>
      simp only [toggle, dite_eq_left ht, Nat.testBit_xor, Nat.testBit_two_pow, mix_bit]
      by_cases hi : t = i
      · subst i
        cases hs : s.val.testBit t <;> cases hr : r.val.testBit t <;> simp_all
      · simp [hi, show i < t+1 ↔ i < t by omega]
  · next h =>
      rw [mix_bit,mix_bit]
      by_cases hi : t = i
      · subst i
        cases hs : s.val.testBit t <;> cases hr : r.val.testBit t <;> simp_all
      · simp [show i < t+1 ↔ i < t by omega]

/-- A single circuit for all source lists, destination lists and loads.
The designated header bits are the bitwise differences from the packet's
active rank. Both stages propagate the full packet, including its header.
The network never needs an externally computed per-stage control array. -/
theorem dynamic_pair (L : ℕ) (a : Fin w) (b c : ℕ → Fin w) :
    ∃ net : BCircuit (2^L*w) (2^L*w),
      net.size ≤ 2*L*(2^L*80+4*2^L*w) ∧ net.depth ≤ 30*L ∧
      ∀ (m : ℕ) (_h : m ≤ 2^L) (s d : Fin m → Fin (2^L)), StrictMono s → StrictMono d →
      ∀ (z : Fin m → Fin w → Bool) (x : Fin (2^L*w) → Bool), Placed a s z x →
      (∀ r t, t < L → z r (b t) = ((s r).val.testBit t ^^ r.val.testBit t)) →
      (∀ r t, t < L → z r (c t) = ((d r).val.testBit t ^^ r.val.testBit t)) →
      Placed a d z (net.eval x) := by
  let p := toggle L
  let q := fun t => p (L-(t+1))
  let c' := fun t => c (L-(t+1))
  let left := butterfly p a b L
  let right := butterfly q a c' L
  obtain ⟨hl,hl'⟩ := butterfly_bounds p a b L
  obtain ⟨hr,hr'⟩ := butterfly_bounds q a c' L
  refine ⟨right.comp left,?_,?_,?_⟩
  · rw [comp_size,mul_assoc 2 L,two_mul]
    exact Nat.add_le_add hl hr
  · exact (comp_depth_le _ _).trans ((Nat.add_le_add hl' hr').trans (by omega))
  intro m h s d hs hd z x hx hb hc
  have hleft : Placed a (rankSlot h) z (left.eval x) := by
    let f := fun t i => mix (s i) (rankSlot h i) t
    have hf : f 0 = s := funext fun i => mix_zero _ _
    have hL : f L = rankSlot h := funext fun i => mix_last _ _
    rw [← hL]
    apply butterfly_eval (fun t => toggle_inv L t) f (mix_inj h s hs) (by rwa [hf])
    intro t ht r
    rw [hb r t ht]
    exact mix_switch _ (rankSlot h r) ht
  let g := fun t i => mix (d i) (rankSlot h i) (L-t)
  have hg : g 0 = rankSlot h := funext fun i => mix_last _ _
  have hL : g L = d := funext fun i => by simp [g,mix_zero]
  rw [comp_eval,← hL]
  apply butterfly_eval (fun t => toggle_inv L (L-(t+1))) g
    (fun t => mix_inj h d hd (L-t)) (by rwa [hg])
  intro t ht r
  have hh := mix_switch (d r) (rankSlot h r) (show L-(t+1) < L by omega)
  unfold g c'
  rw [hc r _ (by omega), show L-t = L-(t+1)+1 by omega, ← hh]
  unfold rankSlot
  split <;> simp [toggle_inv]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.CircuitBounds
