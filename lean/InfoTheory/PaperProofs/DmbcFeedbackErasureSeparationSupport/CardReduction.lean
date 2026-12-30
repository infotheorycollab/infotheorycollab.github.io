import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardModel
import InfoTheory.Bridge.ChannelCoding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-! Conical support reduction directly on columns of the kernel. We preserve
the row sums and one homogeneous entropy statistic per information coordinate. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset Module
open scoped Classical

variable {Z X U I E : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : I → Type} [∀ i, Fintype (Y i)]

private theorem reduceCone [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : (X → ℝ) → E) (hF : ∀ a : ℝ, 0 ≤ a → ∀ x, 0 ≤ x → F (a • x) = a • F x)
    (n : ℕ) (hn : finrank ℝ E ≤ n) {U : Type} [Fintype U] (x : U → X → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : Fin n → X → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, F (y j) = ∑ i, F (x i) := by
  have h0 : F 0 = 0 := by simpa using hF 0 le_rfl 0 le_rfl
  by_cases h : Fintype.card U ≤ n
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := U) (β := Fin n)
      (by simpa using h)
    let y := Function.extend e x (fun _ => 0)
    refine ⟨y, fun j => ?_, Eq.symm (Fintype.sum_of_injective e e.injective _ _ ?_ ?_)⟩
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        simpa [y, e.injective.extend_apply] using hx i
      · simp [y, Function.extend_apply' _ _ _ hj]
    · intro j hj
      simp [y, Function.extend_apply' _ _ _ hj, h0]
    · intro i
      simp [y, e.injective.extend_apply]
  have hdep : ¬LinearIndependent ℝ (fun i => F (x i)) :=
    fun hi => h (hi.fintype_card_le_finrank.trans hn)
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hp : ∃ a : U → ℝ, (∑ j, a j • F (x j)) = 0 ∧ 0 < a i := by
    rcases hi.lt_or_gt with hneg | hpos
    · exact ⟨fun j => -g j, by simp [neg_smul, hg], neg_pos.mpr hneg⟩
    · exact ⟨g,hg,hpos⟩
  obtain ⟨a,ha,hai⟩ := hp
  obtain ⟨k,_,hk⟩ := univ.exists_max_image a ⟨i,mem_univ i⟩
  have hk0 := hai.trans_le (hk i (mem_univ i))
  let b (j : U) := 1 - (a k)⁻¹ * a j
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr ((inv_mul_le_iff₀ hk0).mpr
    (by simpa using hk j (mem_univ j)))
  let v (j) := b j • x j
  have hv : ∑ j, F (v j) = ∑ i, F (x i) := by
    simp only [v, fun j => hF (b j) (hb j) (x j) (hx j)]
    simp only [b, sub_smul, one_smul, mul_smul, sum_sub_distrib, ← smul_sum, ha,
      smul_zero, sub_zero]
  let J := {j : U // j ≠ k}
  have hJ : Fintype.card J < Fintype.card U :=
    Fintype.card_subtype_lt (p := fun j => j ≠ k) (x := k) (not_not.mpr rfl)
  obtain ⟨y,hy,he⟩ := reduceCone F hF n hn (fun j : J => v j)
    (fun j => smul_nonneg (hb j) (hx j))
  refine ⟨y,hy,he.trans ?_⟩
  have hz : ∑ j : {j : U // ¬j ≠ k}, F (v j) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [not_not.mp j.2, v, b, hk0.ne', h0]
  simpa only [hz, add_zero] using
    (Fintype.sum_subtype_add_sum_subtype (· ≠ k) (fun j => F (v j))).trans hv
termination_by Fintype.card U

theorem rowEnt_smul (a : ℝ) (ha : 0 ≤ a) (q : X → ℝ) (hq : 0 ≤ q) :
    rowEnt (a • q) = a * rowEnt q := by
  simp only [rowEnt, Pi.smul_apply, smul_eq_mul, fun x => Bridge.negPLogP_mul ha (hq x),
    sum_add_distrib, ← mul_sum, ← sum_mul, Bridge.negPLogP_mul ha (sum_nonneg (fun x _ => hq x))]
  ring

theorem entVec_smul (f : ∀ i, X → Y i) (a : ℝ) (ha : 0 ≤ a) (q : X → ℝ) (hq : 0 ≤ q) :
    entVec f (a • q) = a • entVec f q := by
  refine Prod.ext (rowEnt_smul a ha q hq) (funext fun i => ?_)
  have he : pushRow (f i) (a • q) = a • pushRow (f i) q := by
    funext y
    simp [pushRow, mul_sum, mul_ite]
  change rowEnt (pushRow (f i) (a • q)) = a * rowEnt (pushRow (f i) q)
  rw [he]
  exact rowEnt_smul _ ha _ fun y => sum_nonneg fun x _ => by split <;> [exact hq x; exact le_rfl]

def column (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) (z : Z) (v : X → ℝ) :=
  (v, entVec f (fun x => μ.pmf (z,x) * v x))

theorem column_smul (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) (z : Z)
    (a : ℝ) (ha : 0 ≤ a) (v : X → ℝ) (hv : 0 ≤ v) :
    column μ f z (a • v) = a • column μ f z v := by
  have he : (fun x => μ.pmf (z,x) * (a • v) x) =
      a • (fun x => μ.pmf (z,x) * v x) := by funext x; exact mul_left_comm _ _ _
  unfold column
  rw [he, entVec_smul f a ha _ (fun x => mul_nonneg (μ.nonneg _) (hv x))]
  rfl

variable [Fintype I]

theorem reduce_kernel (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) (hK : Valid K) :
    ∃ L : Z → X → Fin (bound X I) → ℝ, Valid L ∧ residual μ f L = residual μ f K := by
  have hn : finrank ℝ ((X → ℝ) × ℝ × (I → ℝ)) ≤ bound X I := by
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, bound, Nat.add_comm,
      Nat.add_assoc]
  choose v hv he using fun z => reduceCone (column μ f z) (column_smul μ f z)
    (bound X I) hn (fun u x => K z x u) (fun u x => (hK z x).1 u)
  refine ⟨fun z x j => v z j x, fun z x => ⟨fun j => hv z j x, ?_⟩, ?_⟩
  · have e := congrArg (fun r => r.1 x) (he z)
    simpa [Prod.fst_sum, sum_apply, column, (hK z x).2] using e
  · apply sum_congr rfl
    intro z _
    simpa [Prod.snd_sum, column] using congrArg Prod.snd (he z)

theorem mem_tuples_iff (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) (a : ℝ × (I → ℝ)) :
    a ∈ tuples μ f ↔ ∃ K : Z → X → Fin (bound X I) → ℝ, Valid K ∧ gains μ f K = a := by
  constructor
  · rintro ⟨U,inst,K,hK,rfl⟩
    obtain ⟨L,hL,he⟩ := reduce_kernel μ f K hK
    exact ⟨L,hL,by rw [gains,gains,he]⟩
  · rintro ⟨K,hK,rfl⟩
    exact ⟨_,inferInstance,K,hK,rfl⟩

open Lean in
run_cmd do
  for decl in [``reduce_kernel, ``mem_tuples_iff] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc
