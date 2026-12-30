import Mathlib.Probability.HasLawExists
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Defs

/-!
# The two sources exist

`IsBSMS` and `IsGaussMarkov` are satisfiable, so the theorems about them are not vacuous. Both
sources are driven by independent noise variables: `X_1` is a function of the first one, and
`X_{t+1}` is a function of `X_t` and the next one.
-/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω S E : Type*}

/-- The process `X_1 = init ξ_1`, `X_{t+1} = step X_t ξ_{t+1}`. -/
def drive (init : E → S) (step : S → E → S) (ξ : ℕ → Ω → E) : ℕ → Ω → S
  | 0 => fun ω => init (ξ 0 ω)
  | t + 1 => fun ω => step (drive init step ξ t ω) (ξ (t + 1) ω)

variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]

/-- `X_t` is a measurable function of the first `t` noise variables. -/
theorem drive_eq {init : E → S} {step : S → E → S} (hi : Measurable init)
    (hs : Measurable (Function.uncurry step)) (ξ : ℕ → Ω → E) (t : ℕ) :
    ∃ F : (Finset.range (t + 1) → E) → S, Measurable F ∧
      ∀ ω, drive init step ξ t ω = F fun i => ξ i ω := by
  induction t with
  | zero =>
    exact ⟨fun z => init (z ⟨0, by simp⟩), hi.comp (measurable_pi_apply _), fun ω => rfl⟩
  | succ t ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨fun z => step (F fun i => z ⟨i, Finset.mem_range.2
        ((Finset.mem_range.1 i.2).trans (Nat.lt_succ_self _))⟩) (z ⟨t + 1, by simp⟩), ?_, ?_⟩
    · exact hs.comp ((hF.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).prodMk
        (measurable_pi_apply _))
    · intro ω
      change step (drive init step ξ t ω) (ξ (t + 1) ω) = _
      rw [h ω]

theorem measurable_drive {init : E → S} {step : S → E → S} (hi : Measurable init)
    (hs : Measurable (Function.uncurry step)) {ξ : ℕ → Ω → E} (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (drive init step ξ t) := by
  obtain ⟨F, hF, h⟩ := drive_eq hi hs ξ t
  rw [show drive init step ξ t = fun ω => F fun i => ξ i ω from funext h]
  exact hF.comp (measurable_pi_iff.2 fun i => hξ i)

/-- The next noise variable is independent of the past of the process. -/
theorem indep_drive {μ : Measure Ω} {init : E → S} {step : S → E → S} (hi : Measurable init)
    (hs : Measurable (Function.uncurry step)) {ξ : ℕ → Ω → E} (hξ : ∀ t, Measurable (ξ t))
    (hind : iIndepFun ξ μ) (t : ℕ) :
    IndepFun (hist (drive init step ξ) (t + 1)) (ξ (t + 1)) μ := by
  choose F hF h using drive_eq (Ω := Ω) hi hs ξ
  have h1 := hind.indepFun_finset (Finset.range (t + 1)) {t + 1} (by simp) hξ
  have hsub : ∀ i : Fin (t + 1), ∀ j : Finset.range ((i : ℕ) + 1),
      (j : ℕ) ∈ Finset.range (t + 1) := fun i j =>
    Finset.mem_range.2 (by have := Finset.mem_range.1 j.2; have := i.2; omega)
  have hψ : Measurable fun z : ({t + 1} : Finset ℕ) → E =>
      z ⟨t + 1, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
  have h2 := h1.comp
    (φ := fun z (i : Fin (t + 1)) => F i fun j => z ⟨j, hsub i j⟩)
    (ψ := fun z : ({t + 1} : Finset ℕ) → E => z ⟨t + 1, Finset.mem_singleton_self _⟩)
    (measurable_pi_iff.2 fun i => (hF i).comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply _))
    hψ
  have e : hist (drive init step ξ) (t + 1)
      = (fun z (i : Fin (t + 1)) => F i fun j => z ⟨j, hsub i j⟩)
        ∘ (fun ω (i : Finset.range (t + 1)) => ξ i ω) := by
    funext ω i
    exact h i ω
  rw [e]
  exact h2

/-- The law on `{0,1}` with probability `p` of `1`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem isProbabilityMeasure_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

theorem coin_true {p : ℝ} (h0 : 0 ≤ p) : (coin p).real {true} = p := by
  simp [coin, Measure.real, h0]

/-- The binary symmetric Markov source exists for every flip probability. -/
theorem exists_isBSMS {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Bool),
      IsProbabilityMeasure μ ∧ IsBSMS μ p X := by
  have hq : ∀ t : ℕ, 0 ≤ (if t = 0 then 1 / 2 else p) ∧ (if t = 0 then 1 / 2 else p) ≤ 1 := by
    intro t
    split_ifs
    · norm_num
    · exact ⟨h0, h1⟩
  haveI : ∀ t : ℕ, IsProbabilityMeasure (coin (if t = 0 then 1 / 2 else p)) := fun t =>
    isProbabilityMeasure_coin (hq t).1 (hq t).2
  obtain ⟨Ω, mΩ, μ, ξ, hm, hlaw, hind, hμ⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ => Bool) (fun t => coin (if t = 0 then 1 / 2 else p))
  have hi : Measurable (id : Bool → Bool) := measurable_id
  have hs : Measurable (Function.uncurry xor) := measurable_of_countable _
  have hreal : ∀ t, μ.real (ξ t ⁻¹' {true}) = if t = 0 then 1 / 2 else p := fun t => by
    rw [← map_measureReal_apply (hm t) (MeasurableSet.singleton _), (hlaw t).map_eq,
      coin_true (hq t).1]
  refine ⟨Ω, mΩ, μ, drive id xor ξ, hμ, measurable_drive hi hs hm, ?_, fun t => ?_, fun t => ?_⟩
  · change μ.real (ξ 0 ⁻¹' {true}) = 1 / 2
    simpa using hreal 0
  · have e : {ω | drive id xor ξ (t + 1) ω ≠ drive id xor ξ t ω} = ξ (t + 1) ⁻¹' {true} := by
      ext ω
      change xor (drive id xor ξ t ω) (ξ (t + 1) ω) ≠ drive id xor ξ t ω ↔ ξ (t + 1) ω = true
      cases drive id xor ξ t ω <;> cases ξ (t + 1) ω <;> simp
    rw [e]
    simpa using hreal (t + 1)
  · have e : (fun ω => xor (drive id xor ξ (t + 1) ω) (drive id xor ξ t ω)) = ξ (t + 1) := by
      funext ω
      change xor (xor (drive id xor ξ t ω) (ξ (t + 1) ω)) (drive id xor ξ t ω) = ξ (t + 1) ω
      cases drive id xor ξ t ω <;> cases ξ (t + 1) ω <;> rfl
    rw [e]
    exact indep_drive hi hs hm hind t

/-- The stationary Gauss–Markov source exists. -/
theorem exists_isGaussMarkov (a s2 : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsGaussMarkov μ a s2 X := by
  obtain ⟨Ω, mΩ, μ, ξ, hm, hlaw, hind, hμ⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ => ℝ)
      (fun t => gaussianReal 0 (Real.toNNReal (if t = 0 then s2 / (1 - a ^ 2) else s2)))
  have hi : Measurable (id : ℝ → ℝ) := measurable_id
  have hs : Measurable (Function.uncurry fun x w : ℝ => a * x + w) := by
    unfold Function.uncurry
    fun_prop
  have e : ∀ t, (fun ω => drive id (fun x w : ℝ => a * x + w) ξ (t + 1) ω
      - a * drive id (fun x w : ℝ => a * x + w) ξ t ω) = ξ (t + 1) := by
    intro t
    funext ω
    change a * _ + ξ (t + 1) ω - a * _ = ξ (t + 1) ω
    ring
  refine ⟨Ω, mΩ, μ, drive id (fun x w : ℝ => a * x + w) ξ, hμ, measurable_drive hi hs hm, ?_,
    fun t => ?_, fun t => ?_⟩
  · change μ.map (ξ 0) = _
    simpa using (hlaw 0).map_eq
  · rw [e]
    simpa using (hlaw (t + 1)).map_eq
  · rw [e]
    exact indep_drive hi hs hm hind t

end InfoTheory.PaperProofs.CausalRdGaussMarkov
