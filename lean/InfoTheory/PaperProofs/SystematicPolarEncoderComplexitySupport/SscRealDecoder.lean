import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SscRealStep

/-! Real-valued full SC and SSC with the per-Rate-1 hypothesis of Theorem 2(a). -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Use the MSB-first pairing from the polar transform. -/
noncomputable def minusInputs {m : ℕ} (α : Word (m + 1) → ℝ) (u : Word m) : ℝ :=
  llrMinus (α (Fin.cons false u)) (α (Fin.cons true u))

noncomputable def plusInputs {m : ℕ} (α : Word (m + 1) → ℝ) (l : Word m → ZMod 2)
    (u : Word m) : ℝ :=
  llrPlus (α (Fin.cons false u)) (α (Fin.cons true u)) (l u)

/-- Combine the decoded child partial sums as in the binary polar butterfly. -/
def mergeDecisions {m : ℕ} (l r : Word m → ZMod 2) (v : Word (m + 1)) : ZMod 2 :=
  let p := (headWords m).symm v
  if p.1 then r p.2 else l p.2 + r p.2

/-- The full recursion visits both children even when the current node is pure. -/
noncomputable def fullSC : (m : ℕ) → (Word m → Prop) → (Word m → ℝ) → Word m → ZMod 2
  | 0, p, α => by
      classical
      exact fun w => if p w then hardBit (α w) else 0
  | m + 1, p, α =>
      let l := fullSC m (headSlice p false) (minusInputs α)
      let r := fullSC m (headSlice p true) (plusInputs α l)
      mergeDecisions l r

theorem fullSC_rateZero (m : ℕ) (p : Word m → Prop) (α : Word m → ℝ) (h : ∀ w, ¬p w) :
    fullSC m p α = 0 := by
  classical
  induction m with
  | zero =>
    funext w
    simp [fullSC, h]
  | succ m ih =>
    have hl (w : Word m) : ¬headSlice p false w := h _
    have hr (w : Word m) : ¬headSlice p true w := h _
    rw [fullSC, ih _ _ hr, ih _ _ hl]
    funext w
    simp [mergeDecisions]

theorem fullSC_rateOne (m : ℕ) (p : Word m → Prop) (α : Word m → ℝ)
    (h : ∀ w, p w) (hα : ∀ w, α w ≠ 0) :
    fullSC m p α = hardBit ∘ α := by
  classical
  induction m with
  | zero =>
    funext w
    simp [fullSC, h]
  | succ m ih =>
    let l := fullSC m (headSlice p false) (minusInputs α)
    have hl : l = hardBit ∘ minusInputs α :=
      ih _ _ (fun _ => h _) (fun _ => llrMinus_ne (hα _) (hα _))
    have hplus (u : Word m) :
        plusInputs α l u ≠ 0 ∧
          hardBit (plusInputs α l u) = hardBit (α (Fin.cons true u)) := by
      rw [hl]
      exact rateOne_plus_sign (hα _) (hα _)
    have hr : fullSC m (headSlice p true) (plusInputs α l) =
        fun u => hardBit (α (Fin.cons true u)) := by
      rw [ih (headSlice p true) (plusInputs α l) (fun u => h (Fin.cons true u))
        (fun u => (hplus u).1)]
      exact funext fun u => (hplus u).2
    change mergeDecisions l (fullSC m (headSlice p true) (plusInputs α l)) = _
    rw [hr, hl]
    funext w
    obtain ⟨⟨b,u⟩, rfl⟩ := (headWords m).surjective w
    rw [mergeDecisions, Equiv.symm_apply_apply]
    cases b
    · simp only [Bool.false_eq_true, ite_false, Function.comp_apply, minusInputs,
        headWords, Fin.consEquiv_apply]
      rw [hardBit_llrMinus (hα _) (hα _), add_assoc]
      have hzero (z : ZMod 2) : z + z = 0 := by
        simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel z
      rw [hzero, add_zero]
    · rfl

namespace PrunedCircuit

/-- Decode with one hard decision per input wire at pure Rate-1 nodes. -/
noncomputable def sscReal : {m : ℕ} → PrunedCircuit m → (Word m → ℝ) → Word m → ZMod 2
  | _, .zero _, _ => 0
  | _, .wires _, α => hardBit ∘ α
  | _, .mixed l r, α =>
      let left := l.sscReal (minusInputs α)
      let right := r.sscReal (plusInputs α left)
      mergeDecisions left right

/-- The nonzero condition is tested on the LLRs entering each visited Rate-1
node, following the actual SSC decisions at every mixed node. -/
def rateOneInputsNonzero : {m : ℕ} → PrunedCircuit m → (Word m → ℝ) → Prop
  | _, .zero _, _ => True
  | _, .wires _, α => ∀ w, α w ≠ 0
  | _, .mixed l r, α =>
      l.rateOneInputsNonzero (minusInputs α) ∧
        r.rateOneInputsNonzero (plusInputs α (l.sscReal (minusInputs α)))

/-- The finite-real codeword agreement in Theorem 2(a). -/
theorem sscReal_eq_fullSC_of_rateOneInputsNonzero (m : ℕ) (p : Word m → Prop) (α : Word m → ℝ)
    (h : (compile m p).rateOneInputsNonzero α) :
    (compile m p).sscReal α = fullSC m p α := by
  classical
  induction m with
  | zero =>
    unfold compile at h ⊢
    split_ifs at h ⊢ with hp
    · have hall (w : Word 0) : p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact hp
      exact (fullSC_rateOne 0 p α hall h).symm
    · have hn (w : Word 0) : ¬p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact hp
      exact (fullSC_rateZero 0 p α hn).symm
  | succ m ih =>
    unfold compile at h ⊢
    split_ifs at h ⊢ with hp hn
    · exact (fullSC_rateOne (m + 1) p α hp h).symm
    · exact (fullSC_rateZero (m + 1) p α hn).symm
    · have hl := ih (headSlice p false) (minusInputs α) h.1
      have hr := ih (headSlice p true)
        (plusInputs α ((compile m (headSlice p false)).sscReal (minusInputs α))) h.2
      rw [sscReal, fullSC, ← hl, hr]

end PrunedCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
