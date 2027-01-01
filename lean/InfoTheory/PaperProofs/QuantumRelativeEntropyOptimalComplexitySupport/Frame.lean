import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.RareBlock
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.TensorHybrid

/-! Insert all inactive columns and test the resampled direction without
spending any extra copies. -/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Orbit RareBlock Toss
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Nonempty E]
  {m k : ℕ} {r a b : ℝ} {μ ν : Law}

theorem insert_test {C : Op D} (hc : C.PosSemidef) (hc' : C.trace = 1)
    {V : Matrix D E ℂ} (hv : Vᴴ*V=1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {H : Op (Hist m D)} (hH : 0 ≤ H) (hH' : H ≤ 1) :
    ∃ N : Op (Hist m E), 0 ≤ N ∧ N ≤ 1 ∧
      ∀ T : Op E, T.trace = 1 → (N * power m T).trace =
        (H*power m (((1-t:ℝ):ℂ) • C+(t:ℂ) • (V*T*Vᴴ))).trace := by
  have hu (z : Mask m) : used z ≤ m := by
    unfold used
    exact (sum_le_sum (g := fun _ => 1) (fun i _ => by split <;> omega)).trans (by simp)
  let N (A : Op (Hist m D)) := ∑ z : Mask m,
    (weight t z:ℂ) • pullBranch C V z (hu z) A
  have hn {A : Op (Hist m D)} (ha : 0 ≤ A) : 0 ≤ N A :=
    (Matrix.posSemidef_sum univ fun z _ =>
      (pullBranch_pos V _ _ ha.posSemidef).smul (Complex.zero_le_real.mpr (weight_nonneg ht z))).nonneg
  refine ⟨N H,hn hH,?_,?_⟩
  · have hsum : N H + N (1-H) = 1 := by
      unfold N
      rw [← Finset.sum_add_distrib]
      have he (z : Mask m) : pullBranch C V z (hu z) H + pullBranch C V z (hu z) (1-H) = 1 := by
        have h := pullBranch_sum C V z (hu z) (fun b : Bool => if b then H else 1-H)
        simpa [pullBranch_one hc hc' hv, add_comm] using h.symm
      simp_rw [← smul_add,he,← Finset.sum_smul,← Complex.ofReal_sum,Toss.total,Complex.ofReal_one,one_smul]
    rw [← hsum]
    exact le_add_of_nonneg_right (hn (sub_nonneg.mpr hH'))
  intro T hT
  unfold N
  rw [Toss.expand, Finset.sum_mul, Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul,trace_smul,pullBranch_eval hc V z _ _ hT]

lemma state_trace (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1) (g : GroupE E) (l : ℝ) :
    (state (random X g) l).trace = 1 := by
  have hp : (Fintype.card E:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [state, trace_add, trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,trace_vecMulVec,
    dotProduct_comm,unit_random X hx g, trace_one,div_mul_cancel₀ _ hp]
  ring


theorem inserted_contrast (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    {X : Matrix Unit E ℂ} (hx : X*Xᴴ=1)
    {C : Op D} (hc : C.PosSemidef) (hc' : C.trace = 1)
    {V : Matrix D E ℂ} (hv : Vᴴ*V=1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {H : Op (Hist m D)} (hH : 0 ≤ H) (hH' : H ≤ 1) :
    let prob := fun g x => (H * power m (((1-t:ℝ):ℂ) • C+
      (t:ℂ) • (V*state (random X g) (a*x+b)*Vᴴ))).trace.re
    |(∫ g, μ (prob g) ∂uniform E) - (∫ g, ν (prob g) ∂uniform E)| ≤ √(8*(1/2:ℝ)^k) := by
  intro prob
  obtain ⟨N,hN,hN',he⟩ := insert_test hc hc' hv ht hH hH'
  obtain ⟨T,hT⟩ := family_exists h m X a b
  obtain ⟨U,hU⟩ := family_exists h' m X a b
  have aux {ρ : Law} {F : Family m E} (hf : Represents ρ m X a b F) :
      (∫ g, ρ (prob g) ∂uniform E) = (N*average F).trace.re := by
    have eq (g : GroupE E) : ρ (prob g) = 1 * pair N (F g) := by
      rw [hf.2]
      apply congrArg ρ
      funext x
      simp only [prob,pair,LinearMap.coe_mk,AddHom.coe_mk,hN.posSemidef.isHermitian.eq,
        tensorState,he _ (state_trace X hx g _),one_mul]
    simp_rw [eq]
    rw [pair_integral hf.1]
    simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,hN.posSemidef.isHermitian.eq,one_mul]
  rw [aux hT,aux hU,← Complex.sub_re,← trace_sub,← Matrix.mul_sub]
  exact conditional_test h h' hμ hν hmatch hl hr hm hx hT hU hN hN'

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
