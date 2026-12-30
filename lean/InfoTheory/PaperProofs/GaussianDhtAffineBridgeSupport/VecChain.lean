import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.HopSteps
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.LetterCost

/-! # The relay bound for a block of scalar letters -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- Blocks of real numbers, built one letter at a time. -/
def Vec : ℕ → Type
  | 0 => Unit
  | n + 1 => ℝ × Vec n

instance : ∀ n, MeasurableSpace (Vec n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 => @Prod.instMeasurableSpace ℝ (Vec n) _ (instMeasurableSpaceVec n)

instance : ∀ n, StandardBorelSpace (Vec n)
  | 0 => inferInstanceAs (StandardBorelSpace Unit)
  | n + 1 => by
      have := instStandardBorelSpaceVec n
      exact inferInstanceAs (StandardBorelSpace (ℝ × Vec n))

instance : ∀ n, Nonempty (Vec n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => by
      have := instNonemptyVec n
      exact inferInstanceAs (Nonempty (ℝ × Vec n))

/-- The standard normal block law. -/
def vecLaw : ∀ n, Measure (Vec n)
  | 0 => Measure.dirac (() : Unit)
  | n + 1 => (stdNormal.prod (vecLaw n) : Measure (ℝ × Vec n))

instance : ∀ n, IsProbabilityMeasure (vecLaw n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac (() : Unit)))
  | n + 1 => by
      have := instIsProbabilityMeasureVecVecLaw n
      exact inferInstanceAs (IsProbabilityMeasure (stdNormal.prod (vecLaw n)))

/-- Letterwise application of scalar kernels. -/
def vecKernel : ∀ (_ : ℕ → Kernel ℝ ℝ) (n : ℕ), Kernel (Vec n) (Vec n)
  | _, 0 => Kernel.id
  | K, n + 1 => (K 0 ∥ₖ vecKernel (fun i => K (i + 1)) n : Kernel (ℝ × Vec n) (ℝ × Vec n))

instance vecKernel_markov : ∀ (K : ℕ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (K i)] (n : ℕ),
    IsMarkovKernel (vecKernel K n)
  | _, _, 0 => inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel Unit Unit))
  | K, _, n + 1 => by
      have := vecKernel_markov (fun i => K (i + 1)) n
      exact inferInstanceAs (IsMarkovKernel (K 0 ∥ₖ vecKernel (fun i => K (i + 1)) n))

theorem vecKernel_comp : ∀ (K₁ K₂ : ℕ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (K₁ i)]
    [∀ i, IsMarkovKernel (K₂ i)] (n : ℕ),
    vecKernel K₂ n ∘ₖ vecKernel K₁ n = vecKernel (fun i => K₂ i ∘ₖ K₁ i) n
  | _, _, _, _, 0 => Kernel.id_comp _
  | K₁, K₂, _, _, n + 1 => by
      have h := vecKernel_comp (fun i => K₁ (i + 1)) (fun i => K₂ (i + 1)) n
      change (K₂ 0 ∥ₖ vecKernel (fun i => K₂ (i + 1)) n) ∘ₖ
        (K₁ 0 ∥ₖ vecKernel (fun i => K₁ (i + 1)) n) =
        (K₂ 0 ∘ₖ K₁ 0) ∥ₖ vecKernel (fun i => K₂ (i + 1) ∘ₖ K₁ (i + 1)) n
      rw [Kernel.parallelComp_comp_parallelComp, h]

/-- The information about letter `i` given the history and the earlier letters. -/
def infoSeq : ∀ (n : ℕ) {A : Type} [MeasurableSpace A], Measure (A × Vec n) → ℕ → ℝ≥0∞
  | 0, _, _, _, _ => 0
  | n + 1, A, _, J, 0 =>
      klDiv (peel (W := Vec n) (show Measure (A × (ℝ × Vec n)) from J)).fst
        ((peel (W := Vec n) (show Measure (A × (ℝ × Vec n)) from J)).fst.fst.prod stdNormal)
  | n + 1, A, _, J, i + 1 =>
      infoSeq n (peel (W := Vec n) (show Measure (A × (ℝ × Vec n)) from J)) i

theorem fst_prod_dirac_unit {A : Type*} [MeasurableSpace A] (J : Measure (A × Unit))
    [IsProbabilityMeasure J] : J.fst.prod (Measure.dirac ()) = J := by
  rw [Measure.prod_dirac, Measure.fst, Measure.map_map (by fun_prop) measurable_fst]
  exact Measure.map_id

/-- The letter informations add up to the total information. -/
theorem sum_infoSeq : ∀ (n : ℕ) {A : Type} [MeasurableSpace A] (J : Measure (A × Vec n))
    [IsProbabilityMeasure J],
    ∑ i ∈ Finset.range n, infoSeq n J i = klDiv J (J.fst.prod (vecLaw n))
  | 0, A, _, J, _ => by
      have h : J.fst.prod (vecLaw 0) = J := by
        have : IsProbabilityMeasure (show Measure (A × Unit) from J) := ‹_›
        exact fst_prod_dirac_unit (show Measure (A × Unit) from J)
      rw [h, klDiv_self]; simp
  | n + 1, A, _, J, hJ => by
      let J₀ : Measure (A × (ℝ × Vec n)) := J
      have : IsProbabilityMeasure J₀ := hJ
      rw [Finset.sum_range_succ']
      have h := sum_infoSeq n (peel J₀)
      have h2 := klDiv_peel_split J₀ stdNormal (vecLaw n)
      change ∑ i ∈ Finset.range n, infoSeq n (peel J₀) i + klDiv (peel J₀).fst
        ((peel J₀).fst.fst.prod stdNormal) = klDiv J₀ (J₀.fst.prod (stdNormal.prod (vecLaw n)))
      rw [h, h2, add_comm]

theorem infoSeq_ne_top {n : ℕ} {A : Type} [MeasurableSpace A] {J : Measure (A × Vec n)}
    [IsProbabilityMeasure J] (h : klDiv J (J.fst.prod (vecLaw n)) ≠ ∞) {i : ℕ} (hi : i < n) :
    infoSeq n J i ≠ ∞ := by
  rw [← sum_infoSeq] at h
  exact ENNReal.sum_ne_top.mp h i (Finset.mem_range.mpr hi)

/-- Degrading the history can only lose information about each letter. -/
theorem infoSeq_degrade_le : ∀ (n : ℕ) {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsMarkovKernel κ] (J : Measure (A × Vec n)) [IsProbabilityMeasure J] (i : ℕ),
    infoSeq n (degrade κ J) i ≤ infoSeq n J i
  | 0, _, _, _, _, _, _, _, _, _ => le_rfl
  | n + 1, A, B, _, _, κ, _, J, hJ, 0 => by
      let J₀ : Measure (A × (ℝ × Vec n)) := J
      have : IsProbabilityMeasure J₀ := hJ
      change klDiv (peel (degrade κ J₀)).fst ((peel (degrade κ J₀)).fst.fst.prod stdNormal) ≤
        klDiv (peel J₀).fst ((peel J₀).fst.fst.prod stdNormal)
      rw [peel_degrade_fst]
      exact klDiv_degrade_le _ _ _
  | n + 1, A, B, _, _, κ, _, J, hJ, i + 1 => by
      let J₀ : Measure (A × (ℝ × Vec n)) := J
      have : IsProbabilityMeasure J₀ := hJ
      change infoSeq n (peel (degrade κ J₀)) i ≤ infoSeq n (peel J₀) i
      rw [peel_degrade]
      exact infoSeq_degrade_le n _ _ i

/-- **First hop for a block.** -/
theorem hopA_chain : ∀ (n : ℕ) (K : ℕ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (K i)] (f : ℕ → ℝ → ℝ)
    (_ : ∀ i, HopA (K i) (f i)) {A : Type} [MeasurableSpace A] (J : Measure (A × Vec n))
    [IsProbabilityMeasure J], J.snd = vecLaw n → klDiv J (J.fst.prod (vecLaw n)) ≠ ∞ →
    klDiv (J.fst.prod (vecLaw n)) (pushLast (vecKernel K n) J) ≤
      ∑ i ∈ Finset.range n, ENNReal.ofReal (f i (infoSeq n J i).toReal)
  | 0, K, _, f, _, A, _, J, _, _, _ => by
      have h := sum_infoSeq 0 J
      rw [Finset.sum_range_zero] at h
      have h1 : J = J.fst.prod (vecLaw 0) := klDiv_eq_zero_iff.mp h.symm
      have h2 : pushLast (vecKernel K 0) J = J := by
        change (Kernel.id ∥ₖ (Kernel.id : Kernel (Vec 0) (Vec 0))) ∘ₘ J = J
        rw [Kernel.id_parallelComp_id, Measure.id_comp]
      rw [h2, ← h1, klDiv_self]; simp
  | n + 1, K, _, f, hK, A, _, J, hJ, hX, hkl => by
      let J₀ : Measure (A × (ℝ × Vec n)) := J
      have : IsProbabilityMeasure J₀ := hJ
      have hX₀ : J₀.snd = stdNormal.prod (vecLaw n) := hX
      have hs : (peel J₀).snd = vecLaw n := by rw [peel_snd, hX₀, Measure.snd_prod]
      have hs1 : (peel J₀).fst.snd = stdNormal := by rw [peel_fst_snd, hX₀, Measure.fst_prod]
      have hkl₀ : klDiv J₀ (J₀.fst.prod (stdNormal.prod (vecLaw n))) ≠ ∞ := hkl
      rw [klDiv_peel_split] at hkl₀
      obtain ⟨hk1, hk2⟩ := ENNReal.add_ne_top.mp hkl₀
      obtain ⟨L, hLm, hL, hLc⟩ := hK 0 A (peel J₀).fst hs1 hk1
      have hrec := hopA_chain n (fun i => K (i + 1)) (fun i => f (i + 1)) (fun i => hK (i + 1))
        (peel J₀) hs hk2
      have hstep := hopA_step J₀ (K 0) (vecKernel (fun i => K (i + 1)) n) stdNormal (vecLaw n) L hL
      rw [Finset.sum_range_succ']
      exact hstep.trans (add_le_add hrec hLc)

/-- **Second hop for a block**, started from an arbitrary approximation `R` of the relay law. -/
theorem hopB_chain : ∀ (n : ℕ) (a : ℕ → ℝ) (K : ℕ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (K i)]
    (f : ℕ → ℝ → ℝ) (_ : ∀ i, HopB (a i) (K i) (f i)) (_ : ∀ i, Monotone (f i))
    {A : Type} [MeasurableSpace A] (J : Measure (A × Vec n)) [IsProbabilityMeasure J],
    J.snd = vecLaw n → klDiv J (J.fst.prod (vecLaw n)) ≠ ∞ →
    ∀ (R : Measure (A × Vec n)) [IsProbabilityMeasure R],
    klDiv (pushLast (vecKernel (fun i => corrKernel (a i)) n) J) (pushLast (vecKernel K n) R) ≤
      klDiv (J.fst.prod (vecLaw n)) R +
        ∑ i ∈ Finset.range n, ENNReal.ofReal (f i (infoSeq n J i).toReal)
  | 0, a, K, _, f, _, _, A, _, J, _, _, _, R, _ => by
      have h := sum_infoSeq 0 J
      rw [Finset.sum_range_zero] at h
      have h1 : J = J.fst.prod (vecLaw 0) := klDiv_eq_zero_iff.mp h.symm
      have h2 (K' : ℕ → Kernel ℝ ℝ) (M : Measure (A × Vec 0)) :
          pushLast (vecKernel K' 0) M = M := by
        change (Kernel.id ∥ₖ (Kernel.id : Kernel (Vec 0) (Vec 0))) ∘ₘ M = M
        rw [Kernel.id_parallelComp_id, Measure.id_comp]
      rw [h2, h2, ← h1]; simp
  | n + 1, a, K, _, f, hK, hf, A, _, J, hJ, hX, hkl, R, hR => by
      let J₀ : Measure (A × (ℝ × Vec n)) := J
      have : IsProbabilityMeasure J₀ := hJ
      let R₀ : Measure (A × (ℝ × Vec n)) := R
      have : IsProbabilityMeasure R₀ := hR
      have hX₀ : J₀.snd = stdNormal.prod (vecLaw n) := hX
      have hs : (peel J₀).snd = vecLaw n := by rw [peel_snd, hX₀, Measure.snd_prod]
      have hs1 : (peel J₀).fst.snd = stdNormal := by rw [peel_fst_snd, hX₀, Measure.fst_prod]
      have hkl₀ : klDiv J₀ (J₀.fst.prod (stdNormal.prod (vecLaw n))) ≠ ∞ := hkl
      rw [klDiv_peel_split] at hkl₀
      obtain ⟨hk1, hk2⟩ := ENNReal.add_ne_top.mp hkl₀
      obtain ⟨L, hLm, hL, hLc⟩ := hK 0 A (peel J₀).fst hs1 hk1
      let J' := degrade (outKernel (corrKernel (a 0)) L) (peel J₀)
      have hs' : J'.snd = vecLaw n := by rw [degrade_snd, hs]
      have hk' : klDiv J' (J'.fst.prod (vecLaw n)) ≠ ∞ :=
        ne_top_of_le_ne_top hk2 (klDiv_degrade_le _ _ _)
      let ε := ∑ i ∈ Finset.range n, ENNReal.ofReal (f (i + 1) (infoSeq n (peel J₀) i).toReal)
      have hrec (R' : Measure (((A × ℝ) × ℝ) × Vec n)) (_ : IsProbabilityMeasure R') :
          klDiv (pushLast (vecKernel (fun i => corrKernel (a (i + 1))) n) J')
            (pushLast (vecKernel (fun i => K (i + 1)) n) R') ≤
            klDiv (J'.fst.prod (vecLaw n)) R' + ε := by
        refine (hopB_chain n (fun i => a (i + 1)) (fun i => K (i + 1)) (fun i => f (i + 1))
          (fun i => hK (i + 1)) (fun i => hf (i + 1)) J' hs' hk' R').trans
          (add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_))
        exact ENNReal.ofReal_le_ofReal (hf (i + 1) (ENNReal.toReal_mono
          (infoSeq_ne_top hk2 (Finset.mem_range.mp hi)) (infoSeq_degrade_le n _ _ i)))
      have hstep := hopB_step J₀ (corrKernel (a 0)) (K 0)
        (vecKernel (fun i => corrKernel (a (i + 1))) n) (vecKernel (fun i => K (i + 1)) n)
        stdNormal (vecLaw n) R₀ L hL hrec
      rw [Finset.sum_range_succ', add_comm (∑ i ∈ Finset.range n, _), ← add_assoc]
      exact hstep.trans (add_le_add (add_le_add le_rfl hLc) le_rfl)

/-- **The block bound.** For letters with `a i * b i ≤ 0`, the divergence between the null and
alternative laws of the message and the output block is at most the sum of the tangents of the
scalar Gaussian functionals, evaluated at the letter informations. -/
theorem klDiv_block_le (n : ℕ) (a b r : ℕ → ℝ) (ha : ∀ i, a i ^ 2 < 1) (hb : ∀ i, b i ^ 2 < 1)
    (hab : ∀ i, a i * b i ≤ 0) {A : Type} [MeasurableSpace A] (J : Measure (A × Vec n))
    [IsProbabilityMeasure J] (hX : J.snd = vecLaw n) (hkl : klDiv J (J.fst.prod (vecLaw n)) ≠ ∞) :
    klDiv (pushLast (vecKernel (fun i => corrKernel (a i)) n) J)
        (pushLast (vecKernel (fun i => corrKernel (b i)) n) J) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, (gaussianHanValue (a i) (b i) (exp (-2 * r i)) +
        hanSlope (a i) (b i) (exp (-2 * r i)) * ((infoSeq n J i).toReal - r i))) := by
  choose K₁ K₂ f₁ f₂ hm₁ hm₂ hcomp hA hB hmono hval using
    fun i => exists_letterRelay (ha i) (hb i) (hab i) (r i)
  have h1 := hopA_chain n K₁ f₁ hA J hX hkl
  have h2 := hopB_chain n a K₂ f₂ hB hmono J hX hkl (pushLast (vecKernel K₁ n) J)
  rw [pushLast_pushLast, vecKernel_comp] at h2
  simp_rw [hcomp] at h2
  refine h2.trans ((add_le_add h1 le_rfl).trans ?_)
  rw [← Finset.sum_add_distrib]
  have h3 (i : ℕ) := hval i (infoSeq n J i).toReal ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (add_nonneg (h3 i).1 (h3 i).2.1).trans (h3 i).2.2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ENNReal.ofReal_add (h3 i).1 (h3 i).2.1]
  exact ENNReal.ofReal_le_ofReal (h3 i).2.2

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
