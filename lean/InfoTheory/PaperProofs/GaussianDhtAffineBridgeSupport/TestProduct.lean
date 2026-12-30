import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Operational
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Testing independent components separately -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {d : ℕ}

/-- Independent components with laws `P k`, with the two terminals separated. -/
def prodSource (P : Fin d → Measure (X × Y)) : Measure ((Fin d → X) × (Fin d → Y)) :=
  (Measure.pi P).map fun z => (fun k => (z k).1, fun k => (z k).2)

instance (P : Fin d → Measure (X × Y)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (prodSource P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_unzip d).aemeasurable).mpr
    inferInstance

/-- Exchange the time and component indices of independent letters. -/
theorem map_transpose_pi {Z : Type*} [MeasurableSpace Z] (P : Fin d → Measure Z)
    [∀ k, IsProbabilityMeasure (P k)] (n : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi P).map (fun z k i => z i k) =
      Measure.pi fun k => Measure.pi fun _ : Fin n => P k := by
  have hm : Measurable fun (z : Fin n → Fin d → Z) (k : Fin d) (i : Fin n) => z i k := by
    fun_prop
  refine (Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun k => Measure.FiniteSpanningSetsIn.pi fun _ : Fin n =>
      (P k).toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht hts using hs
  have hpre : (fun (z : Fin n → Fin d → Z) (k : Fin d) (i : Fin n) => z i k) ⁻¹' (univ.pi s) =
      univ.pi fun i => univ.pi fun k => t k i := by
    ext z
    simp only [mem_preimage, mem_univ_pi, ← hts]
    exact forall_comm
  have hms : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi fun k => by
    rw [← hts k]; exact MeasurableSet.univ_pi fun i => ht k i (mem_univ i)
  rw [Measure.map_apply hm hms, hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi, ← hts, Measure.pi_pi]
  exact Finset.prod_comm

/-- Accept when every component test accepts. -/
def DetTest.prod {n : ℕ} {M : Fin d → ℕ} (T : ∀ k, DetTest X Y n (M k)) :
    DetTest (Fin d → X) (Fin d → Y) n (∏ k, M k) where
  enc x := finPiFinEquiv fun k => (T k).enc fun i => x i k
  measurable_enc := (measurable_of_finite _).comp (measurable_pi_iff.mpr fun k =>
    (T k).measurable_enc.comp (by fun_prop))
  region := {q | ∀ k, (finPiFinEquiv.symm q.1 k, fun i => q.2 i k) ∈ (T k).region}
  measurableSet_region := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun k => ?_
    have h1 : Measurable fun q : Fin (∏ k, M k) × (Fin n → Fin d → Y) =>
        finPiFinEquiv.symm q.1 k :=
      (measurable_of_finite fun m : Fin (∏ k, M k) => finPiFinEquiv.symm m k).comp measurable_fst
    exact (h1.prodMk (by fun_prop)) (T k).measurableSet_region

theorem DetTest.accept_prod {n : ℕ} {M : Fin d → ℕ} (T : ∀ k, DetTest X Y n (M k))
    (P : Fin d → Measure (X × Y)) [∀ k, IsProbabilityMeasure (P k)] :
    (DetTest.prod T).accept (prodSource P) = ∏ k, (T k).accept (P k) := by
  let S (k : Fin d) : Set (Fin n → X × Y) :=
    {w | ((T k).enc fun i => (w i).1, fun i => (w i).2) ∈ (T k).region}
  have hg (k : Fin d) : MeasurableSet {z : (Fin n → X) × (Fin n → Y) |
      ((T k).enc z.1, z.2) ∈ (T k).region} :=
    (((T k).measurable_enc.comp measurable_fst).prodMk measurable_snd) (T k).measurableSet_region
  have hS (k : Fin d) : MeasurableSet (S k) := measurable_unzip n (hg k)
  have h1 (k : Fin d) : (T k).accept (P k) = (Measure.pi fun _ : Fin n => P k).real (S k) := by
    rw [DetTest.accept, blockLaw, map_measureReal_apply (measurable_unzip n) (hg k)]; rfl
  have hG : MeasurableSet {z : (Fin n → Fin d → X) × (Fin n → Fin d → Y) |
      ((DetTest.prod T).enc z.1, z.2) ∈ (DetTest.prod T).region} :=
    (((DetTest.prod T).measurable_enc.comp measurable_fst).prodMk measurable_snd)
      (DetTest.prod T).measurableSet_region
  have hmp : MeasurePreserving
      (fun (z : Fin n → Fin d → X × Y) (i : Fin n) =>
        ((fun k => (z i k).1, fun k => (z i k).2) : (Fin d → X) × (Fin d → Y)))
      (Measure.pi fun _ : Fin n => Measure.pi P) (Measure.pi fun _ : Fin n => prodSource P) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_unzip d, rfl⟩
  have ht : Measurable fun (z : Fin n → Fin d → X × Y) (k : Fin d) (i : Fin n) => z i k := by
    fun_prop
  rw [DetTest.accept, blockLaw, ← hmp.map_eq, Measure.map_map (measurable_unzip n) hmp.measurable,
    map_measureReal_apply ((measurable_unzip n).comp hmp.measurable) hG]
  have hpre : ((fun z : Fin n → (Fin d → X) × (Fin d → Y) => (fun i => (z i).1, fun i => (z i).2)) ∘
      fun (z : Fin n → Fin d → X × Y) (i : Fin n) =>
        ((fun k => (z i k).1, fun k => (z i k).2) : (Fin d → X) × (Fin d → Y))) ⁻¹'
      {z | ((DetTest.prod T).enc z.1, z.2) ∈ (DetTest.prod T).region} =
      (fun (z : Fin n → Fin d → X × Y) (k : Fin d) (i : Fin n) => z i k) ⁻¹' (univ.pi S) := by
    ext z
    simp [DetTest.prod, S]
  rw [hpre, ← map_measureReal_apply ht (MeasurableSet.univ_pi hS), map_transpose_pi]
  simp_rw [h1]
  simp [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

/-- **Separate testing.** Rates and exponents of independent components add. -/
theorem detAchievable_prod {P Q : Fin d → Measure (X × Y)} [∀ k, IsProbabilityMeasure (P k)]
    [∀ k, IsProbabilityMeasure (Q k)] {x E : Fin d → ℝ}
    (h : ∀ k, DetAchievable (P k) (Q k) (x k) (E k)) :
    DetAchievable (prodSource P) (prodSource Q) (∑ k, x k) (∑ k, E k) := by
  intro ε hε
  let η := min (ε / (d + 1)) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηd : d * η ≤ ε := by
    have h1 : η * (d + 1) ≤ ε := by
      calc η * (d + 1) ≤ ε / (d + 1) * (d + 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ε := by field_simp
    linarith
  choose N hN using fun k => h k η hη
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  choose M T hM hp hq using fun k => hN k n ((Finset.le_sup (Finset.mem_univ k)).trans hn)
  refine ⟨∏ k, M k, DetTest.prod T, ?_, ?_, ?_⟩
  · push_cast
    rw [Finset.mul_sum, exp_sum]
    exact Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => hM k
  · rw [DetTest.accept_prod]
    have h1 : (1 - η) ^ d ≤ ∏ k, (T k).accept (P k) := by
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin d => 1 - η)
        (g := fun k => (T k).accept (P k)) (fun _ _ => by linarith) fun k _ => hp k
      simpa using this
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) d
    have h3 : (1 + -η) ^ d = (1 - η) ^ d := by ring
    rw [h3] at h2
    linarith
  · rw [DetTest.accept_prod]
    calc ∏ k, (T k).accept (Q k) ≤ ∏ k, exp (-(n * (E k - η))) :=
          Finset.prod_le_prod₀ (fun k _ => measureReal_nonneg) fun k _ => hq k
      _ = exp (-(n * (∑ k, E k - d * η))) := by
          rw [← exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp
      _ ≤ _ := by
          refine exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
          linarith

theorem DetAchievable.mono_rate {P Q : Measure (X × Y)} {r r' E : ℝ} (hr : r ≤ r')
    (h : DetAchievable P Q r E) : DetAchievable P Q r' E := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  exact ⟨M, T, h1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n))), h2, h3⟩

/-- The test that always accepts. -/
theorem detAchievable_zero (P Q : Measure (X × Y)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r : ℝ} (hr : 0 ≤ r) : DetAchievable P Q r 0 := by
  intro ε hε
  refine ⟨0, fun n _ => ⟨1, ⟨fun _ => 0, measurable_const, univ, MeasurableSet.univ⟩, ?_, ?_, ?_⟩⟩
  · simpa using mul_nonneg (Nat.cast_nonneg n) hr
  · have : (DetTest.mk (n := n) (M := 1) (fun _ => 0) measurable_const univ
        MeasurableSet.univ).accept P = 1 := by simp [DetTest.accept]
    rw [this]; linarith
  · have : (DetTest.mk (n := n) (M := 1) (fun _ => 0) measurable_const univ
        MeasurableSet.univ).accept Q = 1 := by simp [DetTest.accept]
    rw [this, ← exp_zero]
    refine exp_le_exp.mpr ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le
    linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
