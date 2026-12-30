import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrefixSplit

/-! The explicit pruned binary butterfly and its two layers of XOR gates. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Separate the first bit from the remaining word. -/
abbrev headWords (m : ℕ) : Bool × Word m ≃ Word (m + 1) :=
  Fin.consEquiv (fun _ => Bool)

/-- The two-by-two upper butterfly kernel. -/
def headKernel : Matrix Bool Bool (ZMod 2) := fun b c => if b ≤ c then 1 else 0

theorem upper_head (m : ℕ) :
    (upper (m + 1)).submatrix (headWords m) (headWords m) = headKernel ⊗ₖ upper m := by
  classical
  ext x y
  have order : headWords m x ≤ headWords m y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
    simp [headWords, Pi.le_def, Fin.forall_fin_succ]
  simp only [Matrix.submatrix_apply, upper_entry, order]
  change (if x.1 ≤ y.1 ∧ x.2 ≤ y.2 then 1 else 0) =
    headKernel x.1 y.1 * upper m x.2 y.2
  by_cases hb : x.1 ≤ y.1 <;> by_cases hw : x.2 ≤ y.2 <;> simp [headKernel, upper_entry, hb, hw]

/-- Restrict a set of words to the specified first bit. -/
def headSlice {m : ℕ} (p : Word (m + 1) → Prop) (b : Bool) (v : Word m) : Prop :=
  p (Fin.cons b v)

instance headSliceDecidable {m : ℕ} (p : Word (m + 1) → Prop) [DecidablePred p]
    (b : Bool) : DecidablePred (headSlice p b) := fun u => ‹DecidablePred p› _

/-- The two masked passes before any information-set assumption is used. -/
noncomputable def maskedUpper {m : ℕ} (p : Word m → Prop) [DecidablePred p] :
    Matrix (Word m) (Word m) (ZMod 2) :=
  upper m * indicatorDiagonal p * upper m

theorem indicatorDiagonal_head {m : ℕ} (p : Word (m + 1) → Prop) [DecidablePred p] :
    (indicatorDiagonal p).submatrix (headWords m) (headWords m) =
      prefixDiagonal (fun b => indicatorDiagonal (headSlice p b)) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, prefixDiagonal_entry]
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2
  · have he : x = y := Prod.ext hx hy
    subst y
    simp [indicatorDiagonal, headSlice, headWords]
  all_goals simp [indicatorDiagonal, Matrix.diagonal_apply_ne, hx, hy]

theorem maskedUpper_head {m : ℕ} (p : Word (m + 1) → Prop) [DecidablePred p] :
    (maskedUpper p).submatrix (headWords m) (headWords m) =
      (headKernel ⊗ₖ (1 : Matrix (Word m) (Word m) (ZMod 2))) *
        prefixDiagonal (fun b => maskedUpper (headSlice p b)) *
        (headKernel ⊗ₖ (1 : Matrix (Word m) (Word m) (ZMod 2))) := by
  unfold maskedUpper
  rw [← Matrix.submatrix_mul_equiv _ _ _ (headWords m) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (headWords m) _,
    upper_head, indicatorDiagonal_head]
  exact prefixConjugation _ _ _

theorem maskedUpper_identity {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (h : ∀ w, p w) : maskedUpper p = 1 := by
  have hi : indicatorDiagonal p = 1 := by simp [indicatorDiagonal, h]
  rw [maskedUpper, hi, mul_one, upper_involutive]

theorem maskedUpper_zero {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (h : ∀ w, ¬p w) : maskedUpper p = 0 := by
  have hi : indicatorDiagonal p = 0 := by simp [indicatorDiagonal, h]
  rw [maskedUpper, hi, mul_zero, zero_mul]

/-- One layer of independent fan-in-two XOR gates. The other wires pass through. -/
def headMix {m : ℕ} (x : Bool × Word m → ZMod 2) (w : Bool × Word m) : ZMod 2 :=
  if w.1 then x (true, w.2) else x (false, w.2) + x (true, w.2)

theorem headButterfly_eval {m : ℕ} (x : Bool × Word m → ZMod 2) :
    (headKernel ⊗ₖ (1 : Matrix (Word m) (Word m) (ZMod 2))) *ᵥ x = headMix x := by
  classical
  funext w
  rcases w with ⟨b, u⟩
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, headKernel]
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  cases b <;> simp [headMix, add_comm]

theorem prefixDiagonal_eval {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (C : A → Matrix B B (ZMod 2)) (x : A × B → ZMod 2) (u : A × B) :
    (prefixDiagonal C *ᵥ x) u = (C u.1 *ᵥ fun v => x (u.1, v)) u.2 := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [prefixDiagonal_entry, ite_mul, zero_mul]
  rw [Finset.sum_eq_single u.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Each of the entry and exit stages has one XOR at each suffix coordinate. -/
def headGateCount (m : ℕ) : ℕ := Fintype.card (Word m)

theorem two_head_gate_layers (m : ℕ) : headGateCount m + headGateCount m = 2 ^ (m + 1) := by
  simp [headGateCount, pow_succ, Nat.mul_two]

/-- A mixed node consists of both child circuits bracketed by two layers of XOR
gates. Pure nodes use free wires or constants. -/
inductive PrunedCircuit : ℕ → Type
  | zero (m : ℕ) : PrunedCircuit m
  | wires (m : ℕ) : PrunedCircuit m
  | mixed {m : ℕ} (left right : PrunedCircuit m) : PrunedCircuit (m + 1)

namespace PrunedCircuit

def gates : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ => 0
  | _, .wires _ => 0
  | _, @mixed m left right => (headGateCount m + headGateCount m) + left.gates + right.gates

def eval : {m : ℕ} → PrunedCircuit m → (Word m → ZMod 2) → Word m → ZMod 2
  | _, .zero _, _ => 0
  | _, .wires _, x => x
  | _, .mixed left right, x =>
      let inputs := headMix (x ∘ headWords _)
      let subwires : Bool × _ → ZMod 2 := fun u =>
        if u.1 then right.eval (fun v => inputs (true, v)) u.2
        else left.eval (fun v => inputs (false, v)) u.2
      headMix subwires ∘ (headWords _).symm

noncomputable def compile : (m : ℕ) → (Word m → Prop) → PrunedCircuit m
  | 0, p => by
      classical
      exact if p (fun i => Fin.elim0 i) then .wires 0 else .zero 0
  | m + 1, p => by
      classical
      exact if ∀ w, p w then .wires (m + 1)
        else if ∀ w, ¬p w then .zero (m + 1)
        else .mixed (compile m (headSlice p false)) (compile m (headSlice p true))

theorem eval_compile (m : ℕ) (p : Word m → Prop) [DecidablePred p] (x : Word m → ZMod 2) :
    (compile m p).eval x = maskedUpper p *ᵥ x := by
  classical
  induction m with
  | zero =>
    unfold compile
    split_ifs with h
    · have hall (w : Word 0) : p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact h
      simp [eval, maskedUpper_identity p hall]
    · have hnone (w : Word 0) : ¬p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact h
      simp [eval, maskedUpper_zero p hnone]
  | succ m ih =>
    unfold compile
    split_ifs with hp hnone
    · simp [eval, maskedUpper_identity p hp]
    · simp [eval, maskedUpper_zero p hnone]
    · have hreindex (f g : Word (m + 1) → ZMod 2)
          (h : f ∘ headWords m = g ∘ headWords m) : f = g := by
        funext w
        obtain ⟨u, rfl⟩ := (headWords m).surjective w
        exact congrFun h u
      apply hreindex
      have hcomp :
          (maskedUpper p *ᵥ x) ∘ headWords m =
            (maskedUpper p).submatrix (headWords m) (headWords m) *ᵥ (x ∘ headWords m) := by
        rw [Matrix.submatrix_mulVec_equiv]
        simp [Function.comp_def]
      rw [hcomp, maskedUpper_head, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        headButterfly_eval, headButterfly_eval]
      funext u
      rcases u with ⟨b, u⟩
      rw [Function.comp_apply, eval, Function.comp_apply, Equiv.symm_apply_apply]
      cases b <;> simp [headMix, ih, prefixDiagonal_eval]

end PrunedCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
