import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Defs

/-! Walking a protocol tree step by step: the node reached after `n` bits, its decoding from the
public transcript, and the outputs at the leaf. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

namespace DTree

variable {α β Z : Type}

/-- One step on input `(x, y)`. -/
def step (x : α) (y : β) : DTree α β Z → DTree α β Z
  | leaf zA zB => leaf zA zB
  | alice msg next => next (msg x)
  | bob msg next => next (msg y)

/-- The node reached after `n` steps. -/
def node (x : α) (y : β) (T : DTree α β Z) : ℕ → DTree α β Z
  | 0 => T
  | n + 1 => step x y (node x y T n)

/-- Alice speaks at this node. -/
def isA : DTree α β Z → Bool
  | alice _ _ => true
  | _ => false

/-- Bob speaks at this node. -/
def isB : DTree α β Z → Bool
  | bob _ _ => true
  | _ => false

/-- Alice's bit at this node (`false` elsewhere). -/
def msgA (x : α) : DTree α β Z → Bool
  | alice msg _ => msg x
  | _ => false

/-- Bob's bit at this node (`false` elsewhere). -/
def msgB (y : β) : DTree α β Z → Bool
  | bob msg _ => msg y
  | _ => false

/-- One step driven by a recorded slot pair `(Alice bit, Bob bit)`. -/
def stepB (bb : Bool × Bool) : DTree α β Z → DTree α β Z
  | leaf zA zB => leaf zA zB
  | alice _ next => next bb.1
  | bob _ next => next bb.2

/-- The node reached by following recorded slot pairs. -/
def adv (b : ℕ → Bool × Bool) (T : DTree α β Z) : ℕ → DTree α β Z
  | 0 => T
  | n + 1 => stepB (b n) (adv b T n)

/-- Alice's output at the first leaf along `false` branches. -/
def outA (x : α) : DTree α β Z → Z
  | leaf zA _ => zA x
  | alice _ next => outA x (next false)
  | bob _ next => outA x (next false)

/-- Bob's output at the first leaf along `false` branches. -/
def outB (y : β) : DTree α β Z → Z
  | leaf _ zB => zB y
  | alice _ next => outB y (next false)
  | bob _ next => outB y (next false)

variable (x : α) (y : β)

lemma run_step (T : DTree α β Z) : (step x y T).run x y = T.run x y := by
  cases T <;> rfl

lemma run_node (T : DTree α β Z) (n : ℕ) : (node x y T n).run x y = T.run x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [node, run_step, ih]

lemma depth_step (T : DTree α β Z) : (step x y T).depth ≤ T.depth - 1 := by
  cases T with
  | leaf zA zB => simp [step, depth]
  | alice msg next =>
    simp only [step, depth, Nat.add_sub_cancel]
    cases msg x
    · exact le_max_left _ _
    · exact le_max_right _ _
  | bob msg next =>
    simp only [step, depth, Nat.add_sub_cancel]
    cases msg y
    · exact le_max_left _ _
    · exact le_max_right _ _

lemma depth_node (T : DTree α β Z) (n : ℕ) : (node x y T n).depth ≤ T.depth - n := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have := depth_step x y (node x y T n)
    simp only [node]
    omega

lemma run_of_depth_zero (T : DTree α β Z) (h : T.depth = 0) :
    T.run x y = (outA x T, outB y T) := by
  cases T with
  | leaf zA zB => rfl
  | alice msg next => simp [depth] at h
  | bob msg next => simp [depth] at h

/-- After `C ≥ depth` steps, the outputs are read off the reached node. -/
lemma run_eq_out (T : DTree α β Z) (C : ℕ) (hC : T.depth ≤ C) :
    T.run x y = (outA x (node x y T C), outB y (node x y T C)) := by
  rw [← run_node x y T C]
  apply run_of_depth_zero
  have := depth_node x y T C
  omega

lemma adv_congr (b b' : ℕ → Bool × Bool) (T : DTree α β Z) (n : ℕ)
    (h : ∀ m < n, b m = b' m) : adv b T n = adv b' T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [adv]
    rw [ih (fun m hm => h m (by omega)), h n (by omega)]

/-- Following the true transcript bits reproduces the reached node. -/
lemma adv_eq_node (b : ℕ → Bool × Bool) (T : DTree α β Z) (n : ℕ)
    (h : ∀ m < n, (isA (node x y T m) = true → (b m).1 = msgA x (node x y T m)) ∧
      (isB (node x y T m) = true → (b m).2 = msgB y (node x y T m))) :
    adv b T n = node x y T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [adv, node]
    rw [ih (fun m hm => h m (by omega))]
    obtain ⟨hA, hB⟩ := h n (by omega)
    generalize node x y T n = N at hA hB
    cases N with
    | leaf zA zB => rfl
    | alice msg next => simp only [stepB, step]; rw [hA rfl]; rfl
    | bob msg next => simp only [stepB, step]; rw [hB rfl]; rfl

lemma isA_isB (T : DTree α β Z) (h : isA T = true) : isB T = false := by
  cases T <;> simp_all [isA, isB]

end DTree

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
