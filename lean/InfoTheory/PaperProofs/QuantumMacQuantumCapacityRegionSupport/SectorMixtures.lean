module

public import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SlotTrace

/-!
# Correlated sector laws at the environment

Two independent distributions on strings may each have arbitrary memory.
We first expand the coherent superposition, including off-diagonal terms,
then trace all but one site of the surviving mixture. The local matrices
may be noncommuting, and coincident matrices for distinct sectors are allowed.
-/
@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I X Y H : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

def marginal (p : (I → X) → ℝ) (t : I) (a : X) : ℝ :=
  ∑ x, if x t = a then p x else 0

def mixSite (p : X → ℝ) (q : Y → ℝ) (W : X → Y → Matrix H H ℂ) :=
  ∑ x, ∑ y, ((p x * q y : ℝ) : ℂ) • W x y

def mixBlock (p : (I → X) → ℝ) (q : (I → Y) → ℝ) (W : X → Y → Matrix H H ℂ) :=
  mixSite p q fun x y => tensor fun t => W (x t) (y t)

/-- Coherent sector expansion, where C is the image of each local
sector cross term after tracing out unneeded systems. -/
def coherentBlock (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (C : X → Y → X → Y → Matrix H H ℂ) :=
  ∑ x, ∑ y, ∑ x', ∑ y',
    ((Real.sqrt (p x * q y) * Real.sqrt (p x' * q y') : ℝ) : ℂ) •
      tensor fun t => C (x t) (y t) (x' t) (y' t)

omit [DecidableEq H] [Fintype H] in
theorem coherentBlock_eq_mix (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (C : X → Y → X → Y → Matrix H H ℂ)
    (hc : ∀ x y x' y', (x,y) ≠ (x',y') → C x y x' y' = 0) :
    coherentBlock p q C = mixBlock p q (fun x y => C x y x y) := by
  have hz : ∀ (x : I → X) (y : I → Y) (x' : I → X) (y' : I → Y),
      (x,y) ≠ (x',y') →
      (tensor fun t => C (x t) (y t) (x' t) (y' t)) = 0 := by
    intro x y x' y' hne
    have hdiff : ∃ t, (x t,y t) ≠ (x' t,y' t) := by
      by_contra! hall
      exact hne (Prod.ext (funext fun t => (Prod.mk.inj (hall t)).1)
        (funext fun t => (Prod.mk.inj (hall t)).2))
    obtain ⟨t,ht⟩ := hdiff
    ext a b
    rw [tensor_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (mem_univ t) (by rw [hc _ _ _ _ ht, Matrix.zero_apply])
  unfold coherentBlock mixBlock mixSite
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [Real.mul_self_sqrt (mul_nonneg (hp x) (hq y))]
    · intro y' _ hne
      rw [hz x y x y' (by grind), smul_zero]
    · simp
  · intro x' _ hne
    apply Finset.sum_eq_zero
    intro y' _
    rw [hz x y x' y' (by grind), smul_zero]
  · simp

omit [DecidableEq H] [Fintype H] in
lemma marginal_avg (p : (I → X) → ℝ) (t : I) (W : X → Matrix H H ℂ) :
    (∑ a, (marginal p t a : ℂ) • W a) = ∑ x, (p x : ℂ) • W (x t) := by
  simp only [marginal, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_smul]

lemma marginal_nonneg (p : (I → X) → ℝ) (hp : ∀ x, 0 ≤ p x) (t : I) (a : X) :
    0 ≤ marginal p t a := by
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp]

lemma marginal_mass (p : (I → X) → ℝ) (t : I) :
    ∑ a, marginal p t a = ∑ x, p x := by
  unfold marginal
  rw [Finset.sum_comm]
  simp

omit [DecidableEq H] [Fintype H] [DecidableEq X] [DecidableEq Y] in
lemma mixSite_as_avg (p : X → ℝ) (q : Y → ℝ) (W : X → Y → Matrix H H ℂ) :
    mixSite p q W = ∑ x, (p x : ℂ) • ∑ y, (q y : ℂ) • W x y := by
  simp only [mixSite, Complex.ofReal_mul, Finset.smul_sum, mul_smul]

theorem slot_mixBlock (t : I) (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (W : X → Y → Matrix H H ℂ) (ht : ∀ x y, (W x y).trace = 1) :
    slot t (mixBlock p q W) = mixSite (marginal p t) (marginal q t) W := by
  unfold mixBlock
  simp only [mixSite_as_avg, map_sum, map_smul, slot_tensor, ht, Finset.prod_const_one, one_smul]
  rw [marginal_avg]
  exact Finset.sum_congr rfl fun x _ => congrArg ((p x : ℂ) • ·) (marginal_avg q t (W (x t))).symm

omit [DecidableEq X] [DecidableEq Y] in
lemma mixBlock_psd (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (W : X → Y → Matrix H H ℂ) (h : ∀ x y, (W x y).PosSemidef) :
    (mixBlock p q W).PosSemidef := by
  refine posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ => ?_
  apply (tensor_psd _ (fun t => h (x t) (y t))).smul
  exact Complex.zero_le_real.mpr (mul_nonneg (hp x) (hq y))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq H] in
lemma mixBlock_trace (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (W : X → Y → Matrix H H ℂ) (h : ∀ x y, (W x y).trace = 1) :
    (mixBlock p q W).trace = 1 := by
  simp only [mixBlock, mixSite, Matrix.trace_sum, Matrix.trace_smul, trace_tensor, h,
    Finset.prod_const_one, smul_eq_mul, mul_one, ← Complex.ofReal_sum, ← Finset.mul_sum,
    hq, hp, Complex.ofReal_one]

variable {R E : Type} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]

/-- One comparison, valid separately for R₁, R₂ and their joint register. -/
theorem coherentBlock_cond_le (ssa : StrongSubadditivity)
    (p : (I → X) → ℝ) (q : (I → Y) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (C : X → Y → X → Y → Matrix (R × E) (R × E) ℂ)
    (hc : ∀ x y x' y', (x,y) ≠ (x',y') → C x y x' y' = 0)
    (hpos : ∀ x y, (C x y x y).PosSemidef) (htr : ∀ x y, (C x y x y).trace = 1) :
    blockCond (coherentBlock p q C) ≤
      ∑ t, cond (mixSite (marginal p t) (marginal q t) (fun x y => C x y x y)) := by
  let W := fun x y => C x y x y
  rw [coherentBlock_eq_mix p q hp hq C hc]
  have hb := blockCond_le_sum ssa _ (mixBlock_psd p q hp hq W hpos)
    (mixBlock_trace p q hp1 hq1 W htr)
  simp_rw [fun t => slot_mixBlock t p q W htr] at hb
  exact hb

/-- Representation of a cut by its coherent sector expansion and its
one-letter branch outputs. The empirical slot laws need not be product
within one sender's string. -/
def SectorCut (p : (I → X) → ℝ) (q : (I → Y) → ℝ) (c : ℝ)
    (f : I → ℝ) : Prop :=
  ∃ (R E : Type) (_fr : Fintype R) (_dr : DecidableEq R)
    (_fe : Fintype E) (_de : DecidableEq E)
    (C : X → Y → X → Y → Matrix (R × E) (R × E) ℂ),
    (∀ x y x' y', (x,y) ≠ (x',y') → C x y x' y' = 0) ∧
    (∀ x y, (C x y x y).PosSemidef) ∧ (∀ x y, (C x y x y).trace = 1) ∧
    c = blockCond (coherentBlock p q C) ∧
    ∀ t, f t = cond (mixSite (marginal p t) (marginal q t) (fun x y => C x y x y))

theorem SectorCut.le_sum (ssa : StrongSubadditivity)
    {p : (I → X) → ℝ} {q : (I → Y) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    {c : ℝ} {f : I → ℝ} (w : SectorCut p q c f) : c ≤ ∑ t, f t := by
  obtain ⟨R,E,fr,dr,fe,de,C,hc,hpos,htr,rfl,hf⟩ := w
  rw [funext hf]
  exact coherentBlock_cond_le ssa p q hp hq hp1 hq1 C hc hpos htr

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
