import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.LocalTransportFull

/-!
# Slices of a finite law along an auxiliary variable

For a law `p` on a finite `Ω` and `W : Ω → V`, the slice `pc p W v` is the conditional law given
`W = v`.  We prove the decompositions used in the converse of Theorem 3:
`CMIf p f g W = Σ_v P(v) · I_v(f; g)`, `MIf p f W = H(f) - Σ_v P(v) H_v(f)`, and the averaging
identity `E G = Σ_v P(v) E_v G`; and the dictionary between the slice law of `(Y₀,Y₁,Y₂)` and the
three-bit law of Lemma 9 (`triE`, `r12`).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

section
variable {Ω : Type} [Fintype Ω] {V : Type} [Fintype V] [DecidableEq V]

/-- The conditional law given `W = v` (zero if `P(W = v) = 0`). -/
noncomputable def pc (p : Ω → ℝ) (W : Ω → V) (v : V) (ω : Ω) : ℝ :=
  if W ω = v then p ω / push W p v else 0

variable (p : Ω → ℝ) (W : Ω → V)

lemma p_zero_of_push_zero (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) (h : push W p (W ω) = 0) : p ω = 0 :=
  le_antisymm (h ▸ push_le_of_mem W p hp ω) (hp ω)

lemma push_mul_pc (hp : ∀ ω, 0 ≤ p ω) (v : V) (ω : Ω) :
    push W p v * pc p W v ω = if W ω = v then p ω else 0 := by
  unfold pc
  split_ifs with h
  · subst h
    by_cases h0 : push W p (W ω) = 0
    · rw [h0, p_zero_of_push_zero p W hp ω h0]; simp
    · field_simp
  · ring

lemma pc_nonneg (hp : ∀ ω, 0 ≤ p ω) (v : V) (ω : Ω) : 0 ≤ pc p W v ω := by
  unfold pc; split_ifs
  · exact div_nonneg (hp ω) (push_nonneg W p hp v)
  · exact le_refl 0

lemma sum_pc (v : V) (hv : 0 < push W p v) : ∑ ω, pc p W v ω = 1 := by
  unfold pc
  have : ∑ ω, (if W ω = v then p ω / push W p v else 0)
      = (∑ ω, if W ω = v then p ω else 0) / push W p v := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  rw [this]; exact div_self hv.ne'

lemma pc_isLaw (hp : IsLaw p) (v : V) (hv : 0 < push W p v) : IsLaw (pc p W v) :=
  ⟨pc_nonneg p W hp.1 v, sum_pc p W v hv⟩

lemma sum_push_W (hp : IsLaw p) : ∑ v, push W p v = 1 := by rw [sum_push]; exact hp.2

/-- Averaging over slices. -/
lemma avg_slices (hp : ∀ ω, 0 ≤ p ω) (G : Ω → ℝ) :
    ∑ ω, p ω * G ω = ∑ v, push W p v * ∑ ω, pc p W v ω * G ω := by
  simp_rw [Finset.mul_sum, ← mul_assoc, push_mul_pc p W hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (W ω)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
  · simp

lemma push_pair {T : Type} [Fintype T] [DecidableEq T] (hp : ∀ ω, 0 ≤ p ω) (F : Ω → T)
    (t : T) (v : V) :
    push (fun ω => (F ω, W ω)) p (t, v) = push W p v * push F (pc p W v) t := by
  show (∑ ω, if (F ω, W ω) = (t, v) then p ω else 0)
      = push W p v * ∑ ω, (if F ω = t then pc p W v ω else 0)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : F ω = t
  · rw [if_pos h1, push_mul_pc p W hp]
    by_cases h2 : W ω = v
    · rw [if_pos (Prod.ext h1 h2), if_pos h2]
    · rw [if_neg (fun h => h2 (Prod.ext_iff.mp h).2), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (Prod.ext_iff.mp h).1), mul_zero]

lemma Hf_W_eq : Hf p W = ∑ v, Real.negMulLog (push W p v) := rfl

/-- Entropy of `(F, W)` through the slices. -/
lemma Hf_pair_decomp {T : Type} [Fintype T] [DecidableEq T] (hp : IsLaw p) (F : Ω → T) :
    Hf p (fun ω => (F ω, W ω))
      = ∑ v, (push W p v * Hf (pc p W v) F + Real.negMulLog (push W p v)) := by
  unfold Hf Hn
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [push_pair p W hp.1 F, Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_push]
  rcases (push_nonneg W p hp.1 v).lt_or_eq with hv | hv
  · rw [sum_pc p W v hv]; ring
  · rw [← hv]; simp

/-- **Conditional mutual information through the slices.** -/
lemma CMIf_decomp {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (hp : IsLaw p) (f : Ω → A) (g : Ω → B) :
    CMIf p f g W = ∑ v, push W p v * MIf (pc p W v) f g := by
  unfold CMIf
  have r : Hf p (fun ω => (f ω, g ω, W ω)) = Hf p (fun ω => ((f ω, g ω), W ω)) :=
    Hf_relabel p _ _ (fun t => (t.1.1, t.1.2, t.2))
      (Function.LeftInverse.injective (g := fun t => ((t.1, t.2.1), t.2.2)) fun _ => rfl)
      fun _ => rfl
  rw [r, Hf_pair_decomp p W hp f, Hf_pair_decomp p W hp g,
    Hf_pair_decomp p W hp (fun ω => (f ω, g ω)), Hf_W_eq p W]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold MIf; ring

/-- **Mutual information with `W` through the slices.** -/
lemma MIf_decomp {A : Type} [Fintype A] [DecidableEq A] (hp : IsLaw p) (f : Ω → A) :
    MIf p f W = Hf p f - ∑ v, push W p v * Hf (pc p W v) f := by
  unfold MIf
  rw [Hf_pair_decomp p W hp f, Hf_W_eq p W, Finset.sum_add_distrib]
  ring

end

section ThreeBits
variable {Ω : Type} [Fintype Ω]

/-- The law of `(Y₀, Y₁, Y₂)` under `q`, in the curried form of Lemma 9. -/
noncomputable def law3 (q : Ω → ℝ) (Y0 Y1 Y2 : Ω → Bool) (a b e : Bool) : ℝ :=
  push (fun ω => (Y0 ω, Y1 ω, Y2 ω)) q (a, b, e)

lemma triE_law3 (q : Ω → ℝ) (Y0 Y1 Y2 : Ω → Bool) (G : Bool → Bool → Bool → ℝ) :
    triE (law3 q Y0 Y1 Y2) G = ∑ ω, q ω * G (Y0 ω) (Y1 ω) (Y2 ω) := by
  rw [sum_mul_comp (fun ω => (Y0 ω, Y1 ω, Y2 ω)) q (fun z => G z.1 z.2.1 z.2.2)]
  unfold triE law3
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

lemma law3_nonneg (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Y0 Y1 Y2 : Ω → Bool) (a b e : Bool) :
    0 ≤ law3 q Y0 Y1 Y2 a b e := push_nonneg _ q hq _

lemma law3_sum (q : Ω → ℝ) (hq : IsLaw q) (Y0 Y1 Y2 : Ω → Bool) :
    triE (law3 q Y0 Y1 Y2) (fun _ _ _ => 1) = 1 := by
  rw [triE_law3]; simp only [mul_one]; exact hq.2

lemma r12_law3 (q : Ω → ℝ) (Y0 Y1 Y2 : Ω → Bool) :
    r12 (law3 q Y0 Y1 Y2) = push (fun ω => (Y1 ω, Y2 ω)) q := by
  funext x
  unfold r12 law3 push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases x with ⟨b, e⟩
  cases h0 : Y0 ω <;> cases h1 : Y1 ω <;> cases h2 : Y2 ω <;> cases b <;> cases e <;>
    simp [h0, h1, h2]

lemma MI_push_pair (q : Ω → ℝ) (Y1 Y2 : Ω → Bool) :
    MI (push (fun ω => (Y1 ω, Y2 ω)) q) = MIf q Y1 Y2 := by
  unfold MI MIf Hf
  rw [mA_eq_push, mB_eq_push, push_push, push_push]
  rfl

end ThreeBits

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
