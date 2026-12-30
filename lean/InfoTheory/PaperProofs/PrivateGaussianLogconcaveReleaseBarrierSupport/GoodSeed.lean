import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Bases

/-!
# Lemma 1: Conditional Good-Seed Reduction

Formalizes Lemma~\ref{lem:good-seed} (joint measurability of the good-seed set `𝒢(D, D')`,
the bad-seed bound `ρ_R(ℛ \ 𝒢(D, D')) ≤ 2 exp(-L/2)`, and the constant-seed identity)
together with the conditional passing-law indistinguishability transfer
(two-sided `(3ε, exp(-L/3))`-indistinguishability and `|log(p/p')| ≤ 2ε` whenever
`max(p, p') > exp(-L/8)`).
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- Good-seed set `𝒢(D, D')` of seeds `r` on which `μ D r` and `μ D' r` are
two-sided `(ε, exp(-L/2))`-indistinguishable. -/
def goodSeeds {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (ε L : ℝ) (μ : (Fin n → Vec d) → R → Measure (ReleaseOut d))
    (D D' : Fin n → Vec d) : Set R :=
  {r : R | TwoSidedIndist ε (Real.exp (-L / 2)) (μ D r) (μ D' r)}

/-- Joint release law `(R, Y)` on `R × ReleaseOut d` from seed distribution `ρ_R`
and conditional Markov kernel `κ : (Fin n → Vec d) → Kernel R (ReleaseOut d)`. -/
noncomputable def jointReleaseMeasure {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (ρ_R : Measure R) (κ : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    (D : Fin n → Vec d) : Measure (R × ReleaseOut d) :=
  ρ_R.compProd (κ D)

/-- Finite Boolean algebra expressions over an index type `ι`. -/
inductive BoolAlgExpr (ι : Type*) : Type _
  | empty : BoolAlgExpr ι
  | atom (i : ι) : BoolAlgExpr ι
  | compl (e : BoolAlgExpr ι) : BoolAlgExpr ι
  | union (e₁ e₂ : BoolAlgExpr ι) : BoolAlgExpr ι

/-- Evaluation of a Boolean algebra expression into sets. -/
def BoolAlgExpr.eval {ι Y : Type*} (B : ι → Set Y) : BoolAlgExpr ι → Set Y
  | .empty => ∅
  | .atom i => B i
  | .compl e => (e.eval B)ᶜ
  | .union e₁ e₂ => e₁.eval B ∪ e₂.eval B

/-- Injective encoding `BoolAlgExpr ℕ → ℕ`. -/
def BoolAlgExpr.encode : BoolAlgExpr ℕ → ℕ
  | .empty => 0
  | .atom i => 4 * i + 1
  | .compl e => 4 * e.encode + 2
  | .union e₁ e₂ => 4 * Nat.pair e₁.encode e₂.encode + 3

lemma BoolAlgExpr.encode_injective : Function.Injective BoolAlgExpr.encode := by
  intro a
  induction a with
  | empty =>
    intro b hb
    cases b with
    | empty => rfl
    | atom _ => simp [BoolAlgExpr.encode] at hb
    | compl _ => simp [BoolAlgExpr.encode] at hb
    | union _ _ => simp [BoolAlgExpr.encode] at hb
  | atom i =>
    intro b hb
    cases b with
    | atom j => simp [BoolAlgExpr.encode] at hb; subst hb; rfl
    | empty => simp [BoolAlgExpr.encode] at hb
    | compl _ => simp [BoolAlgExpr.encode] at hb; omega
    | union _ _ => simp [BoolAlgExpr.encode] at hb; omega
  | compl e ih =>
    intro b hb
    cases b with
    | compl e' =>
      simp only [BoolAlgExpr.encode] at hb
      have h : e.encode = e'.encode := by omega
      rw [ih h]
    | empty => simp [BoolAlgExpr.encode] at hb
    | atom _ => simp [BoolAlgExpr.encode] at hb; omega
    | union _ _ => simp [BoolAlgExpr.encode] at hb; omega
  | union e₁ e₂ ih₁ ih₂ =>
    intro b hb
    cases b with
    | union e₁' e₂' =>
      simp only [BoolAlgExpr.encode] at hb
      have h : Nat.pair e₁.encode e₂.encode = Nat.pair e₁'.encode e₂'.encode := by omega
      have hp := Nat.pair_eq_pair.mp h
      rw [ih₁ hp.1, ih₂ hp.2]
    | empty => simp [BoolAlgExpr.encode] at hb
    | atom _ => simp [BoolAlgExpr.encode] at hb; omega
    | compl _ => simp [BoolAlgExpr.encode] at hb; omega

instance : Countable (BoolAlgExpr ℕ) :=
  Function.Injective.countable BoolAlgExpr.encode_injective

/-- Carathéodory approximation: if a countable algebra `A : ℕ → Set Y` generates the
`σ`-algebra on `Y`, then every measurable set `E` can be approximated arbitrarily closely
in symmetric difference under any finite measure `ν`. -/
lemma caratheodory_approx {Y : Type*} [mY : MeasurableSpace Y]
    (A : ℕ → Set Y) (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_empty : ∃ j, A j = ∅)
    (hA_compl : ∀ j, ∃ k, A k = (A j)ᶜ)
    (hA_union : ∀ j₁ j₂, ∃ k, A k = A j₁ ∪ A j₂)
    (hgen : MeasurableSpace.generateFrom (range A) = mY)
    (ν : Measure Y) [IsFiniteMeasure ν] :
    ∀ E : Set Y, MeasurableSet E → ∀ δ : ℝ, 0 < δ →
      ∃ j : ℕ, ν.real (symmDiff E (A j)) < δ := by
  have hA_finUnion : ∀ (s : Finset ℕ) (idx : ℕ → ℕ), ∃ k, A k = ⋃ n ∈ s, A (idx n) := by
    intro s idx
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨j0, hj0⟩ := hA_empty
      exact ⟨j0, by simp [hj0]⟩
    | insert a s _ ih =>
      obtain ⟨k1, hk1⟩ := ih
      obtain ⟨k2, hk2⟩ := hA_union (idx a) k1
      refine ⟨k2, ?_⟩
      rw [hk2, hk1]
      ext x; simp
  let 𝒮 : MeasurableSpace Y :=
    { MeasurableSet' := fun E => MeasurableSet E ∧ ∀ δ : ℝ, 0 < δ → ∃ j, ν.real (symmDiff E (A j)) < δ
      measurableSet_empty := by
        refine ⟨MeasurableSet.empty, fun δ hδ => ?_⟩
        obtain ⟨j, hj⟩ := hA_empty
        exact ⟨j, by rw [hj, symmDiff_self, measureReal_def]; simp [hδ]⟩
      measurableSet_compl := by
        intro E ⟨hEm, hEa⟩
        refine ⟨hEm.compl, fun δ hδ => ?_⟩
        obtain ⟨j, hj⟩ := hEa δ hδ
        obtain ⟨k, hk⟩ := hA_compl j
        have hcc : symmDiff Eᶜ (A j)ᶜ = symmDiff E (A j) := by
          ext x; simp [symmDiff]; tauto
        exact ⟨k, by rw [hk, hcc]; exact hj⟩
      measurableSet_iUnion := by
        intro f hf
        have hf_meas : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
        refine ⟨MeasurableSet.iUnion hf_meas, fun δ hδ => ?_⟩
        -- Choose N so that ν.real ((⋃ n, f n) \ (⋃ n < N, f n)) < δ / 2
        have h_tendsto : Filter.Tendsto (fun N : ℕ => ν (⋃ n < N, f n)) Filter.atTop
            (nhds (ν (⋃ n, f n))) := by
          have hunion : (⋃ N : ℕ, ⋃ n < N, f n) = ⋃ n, f n := by
            ext x; simp only [mem_iUnion]; constructor
            · rintro ⟨N, n, _, hx⟩; exact ⟨n, hx⟩
            · rintro ⟨n, hx⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hx⟩
          rw [← hunion]
          refine MeasureTheory.tendsto_measure_iUnion_atTop ?_
          intro N₁ N₂ hN x hx
          simp only [mem_iUnion] at hx ⊢
          obtain ⟨n, hn, hx⟩ := hx
          exact ⟨n, lt_of_lt_of_le hn hN, hx⟩
        have h_tendsto_real : Filter.Tendsto (fun N : ℕ => ν.real (⋃ n < N, f n)) Filter.atTop
            (nhds (ν.real (⋃ n, f n))) := by
          simp only [Measure.real_def]
          exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h_tendsto
        rw [Metric.tendsto_atTop] at h_tendsto_real
        obtain ⟨N, hN⟩ := h_tendsto_real (δ / 2) (by positivity)
        have hdist := hN N le_rfl
        rw [Real.dist_eq] at hdist
        have hsub_UN : (⋃ n < N, f n) ⊆ ⋃ n, f n := by
          intro x hx; simp only [mem_iUnion] at hx ⊢; obtain ⟨n, _, hx⟩ := hx; exact ⟨n, hx⟩
        have hUN_meas : MeasurableSet (⋃ n < N, f n) :=
          MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hf_meas n
        have hdiff_lt : ν.real ((⋃ n, f n) \ (⋃ n < N, f n)) < δ / 2 := by
          rw [Measure.real_def, measure_diff hsub_UN hUN_meas.nullMeasurableSet (measure_ne_top _ _),
              ENNReal.toReal_sub_of_le (measure_mono hsub_UN) (measure_ne_top _ _)]
          have hle : ν.real (⋃ n < N, f n) ≤ ν.real (⋃ n, f n) := measureReal_mono hsub_UN
          simp only [Measure.real_def] at hdist hle
          linarith [(abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
        -- For each n < N, choose idx n with ν.real (symmDiff (f n) (A (idx n))) < δ / (2 * (N + 1))
        have hchoose : ∀ n : ℕ, ∃ j, ν.real (symmDiff (f n) (A j)) < δ / (2 * ((N : ℝ) + 1)) :=
          fun n => (hf n).2 _ (by positivity)
        choose idx hidx using hchoose
        obtain ⟨k, hk⟩ := hA_finUnion (Finset.range N) idx
        refine ⟨k, ?_⟩
        -- symmDiff (⋃ n, f n) (A k) ⊆ ((⋃ n, f n) \ (⋃ n < N, f n)) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (A (idx n))
        have hcov : symmDiff (⋃ n, f n) (A k) ⊆
            ((⋃ n, f n) \ (⋃ n < N, f n)) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (A (idx n)) := by
          intro x hx
          rw [hk] at hx
          rcases hx with ⟨hxU, hxnotA⟩ | ⟨hxA, hxnotU⟩
          · by_cases hxUN : x ∈ ⋃ n < N, f n
            · right
              simp only [mem_iUnion] at hxUN
              obtain ⟨n, hn, hxn⟩ := hxUN
              refine mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, Or.inl ⟨hxn, ?_⟩⟩
              intro hxAn
              exact hxnotA (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hxAn⟩)
            · exact Or.inl ⟨hxU, hxUN⟩
          · right
            obtain ⟨n, hn, hxAn⟩ := mem_iUnion₂.mp hxA
            refine mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨hxAn, ?_⟩⟩
            intro hxn
            exact hxnotU (mem_iUnion.mpr ⟨n, hxn⟩)
        have h1 : ν.real (symmDiff (⋃ n, f n) (A k)) ≤
            ν.real ((⋃ n, f n) \ (⋃ n < N, f n)) +
            ν.real (⋃ n ∈ Finset.range N, symmDiff (f n) (A (idx n))) :=
          (measureReal_mono hcov).trans (measureReal_union_le _ _)
        have h2 : ν.real (⋃ n ∈ Finset.range N, symmDiff (f n) (A (idx n))) ≤
            ∑ n ∈ Finset.range N, ν.real (symmDiff (f n) (A (idx n))) :=
          measureReal_biUnion_finset_le _ _
        have h3 : ∑ n ∈ Finset.range N, ν.real (symmDiff (f n) (A (idx n))) ≤
            (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by
          calc ∑ n ∈ Finset.range N, ν.real (symmDiff (f n) (A (idx n)))
              ≤ ∑ _n ∈ Finset.range N, (δ / (2 * ((N : ℝ) + 1))) :=
                Finset.sum_le_sum fun n _ => (hidx n).le
            _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by simp
        have h4 : (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) < δ / 2 := by
          have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
        linarith }
  have hle : mY ≤ 𝒮 := by
    rw [← hgen]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨hA_meas j, fun δ hδ => ⟨j, by rw [symmDiff_self, measureReal_def]; simp [hδ]⟩⟩
  intro E hE
  exact (hle E hE).2

/-- Existence of a countable generating Boolean algebra for `ReleaseOut d`. -/
lemma exists_countable_generating_algebra (d : ℕ) :
    ∃ A : ℕ → Set (ReleaseOut d),
      (∀ j, MeasurableSet (A j)) ∧
      (∃ j, A j = ∅) ∧
      (∀ j, ∃ k, A k = (A j)ᶜ) ∧
      (∀ j₁ j₂, ∃ k, A k = A j₁ ∪ A j₂) ∧
      MeasurableSpace.generateFrom (range A) = (inferInstance : MeasurableSpace (ReleaseOut d)) := by
  obtain ⟨Bset, hB_count, _, hB_basis⟩ :=
    TopologicalSpace.exists_countable_basis (Vec d)
  have hB_nonempty : Bset.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hopen := hB_basis.isOpen_iff.mp isOpen_univ (0 : Vec d) (mem_univ _)
    rcases hopen with ⟨U, hU, _, _⟩
    rw [h] at hU; exact hU
  haveI : Nonempty Bset := hB_nonempty.to_subtype
  haveI : Countable Bset := hB_count.to_subtype
  obtain ⟨enumB, henumB_surj⟩ := exists_surjective_nat Bset
  let Bvec : ℕ → Set (Vec d) := fun i => (enumB i).1
  have hBvec_open : ∀ i, IsOpen (Bvec i) := fun i => hB_basis.isOpen (enumB i).2
  let B : ℕ → Set (ReleaseOut d) := fun i =>
    match i with
    | 0 => {Sum.inr ()}
    | i + 1 => Sum.inl '' Bvec i
  have hB_meas : ∀ i, MeasurableSet (B i) := by
    intro i; cases i with
    | zero =>
      dsimp only [B]
      have h0 : ({Sum.inr ()} : Set (ReleaseOut d)) =
          (Sum.elim (fun _ : Vec d => false) (fun _ : Unit => true)) ⁻¹' {true} := by
        ext y; cases y <;> simp
      rw [h0]
      exact (Measurable.sumElim measurable_const measurable_const) (measurableSet_singleton true)
    | succ i =>
      rw [measurableSet_sum_iff]
      refine ⟨?_, ?_⟩
      · have hpre : (Sum.inl : Vec d → ReleaseOut d) ⁻¹' (Sum.inl '' Bvec i) = Bvec i := by
          ext x; simp
        rw [hpre]; exact (hBvec_open i).measurableSet
      · have hpre : (Sum.inr : Unit → ReleaseOut d) ⁻¹' (Sum.inl '' Bvec i) = ∅ := by
          ext u; simp
        rw [hpre]; exact MeasurableSet.empty
  haveI : Nonempty (BoolAlgExpr ℕ) := ⟨.empty⟩
  obtain ⟨enumE, henumE_surj⟩ := exists_surjective_nat (BoolAlgExpr ℕ)
  let A : ℕ → Set (ReleaseOut d) := fun j => (enumE j).eval B
  have hA_meas : ∀ j, MeasurableSet (A j) := by
    intro j
    suffices ∀ e : BoolAlgExpr ℕ, MeasurableSet (e.eval B) from this (enumE j)
    intro e
    induction e with
    | empty => exact MeasurableSet.empty
    | atom i => exact hB_meas i
    | compl e ih => exact ih.compl
    | union e₁ e₂ ih₁ ih₂ => exact ih₁.union ih₂
  refine ⟨A, hA_meas, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := henumE_surj .empty
    exact ⟨j, by simp [A, hj, BoolAlgExpr.eval]⟩
  · intro j
    obtain ⟨k, hk⟩ := henumE_surj (.compl (enumE j))
    exact ⟨k, by simp [A, hk, BoolAlgExpr.eval]⟩
  · intro j₁ j₂
    obtain ⟨k, hk⟩ := henumE_surj (.union (enumE j₁) (enumE j₂))
    exact ⟨k, by simp [A, hk, BoolAlgExpr.eval]⟩
  · apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨j, rfl⟩
      exact hA_meas j
    · intro E hE
      classical
      rw [measurableSet_sum_iff] at hE
      have hdecomp : E = (Sum.inl '' (Sum.inl ⁻¹' E)) ∪
          (if Sum.inr () ∈ E then {Sum.inr ()} else ∅) := by
        ext y; cases y with
        | inl v => simp
        | inr u => cases u; by_cases h : Sum.inr () ∈ E <;> simp [h]
      rw [hdecomp]
      let mG := MeasurableSpace.generateFrom (range A)
      refine @MeasurableSet.union _ mG _ _ ?_ ?_
      · -- Show every Borel set S ⊆ Vec d has Sum.inl '' S measurable in mG
        have hinl_gen : ∀ S : Set (Vec d), MeasurableSet S → @MeasurableSet _ mG (Sum.inl '' S) := by
          let 𝒯 : MeasurableSpace (Vec d) :=
            { MeasurableSet' := fun S => @MeasurableSet _ mG (Sum.inl '' S)
              measurableSet_empty := by simp [@MeasurableSet.empty _ mG]
              measurableSet_compl := by
                intro S hS
                have hcompl : (Sum.inl '' Sᶜ : Set (ReleaseOut d)) = (Sum.inl '' S ∪ {Sum.inr ()})ᶜ := by
                  ext y; cases y with
                  | inl v => simp
                  | inr u => cases u; simp
                rw [hcompl]
                refine mG.measurableSet_compl _ (@MeasurableSet.union (ReleaseOut d) mG _ _ hS ?_)
                refine MeasurableSpace.measurableSet_generateFrom ?_
                obtain ⟨j, hj⟩ := henumE_surj (.atom 0)
                exact ⟨j, by simp [A, hj, BoolAlgExpr.eval, B]⟩
              measurableSet_iUnion := by
                intro f hf
                rw [Set.image_iUnion]
                exact @MeasurableSet.iUnion _ _ mG _ _ hf }
          have hle : (MeasurableSpace.pi : MeasurableSpace (Vec d)) ≤ 𝒯 := by
            have h_eq : (MeasurableSpace.pi : MeasurableSpace (Fin d → ℝ)) = borel (Fin d → ℝ) :=
              @BorelSpace.measurable_eq (Fin d → ℝ) _ MeasurableSpace.pi Pi.borelSpace
            rw [show (MeasurableSpace.pi : MeasurableSpace (Vec d)) = borel (Vec d) from h_eq]
            refine MeasurableSpace.generateFrom_le ?_
            intro U hU
            have hU_eq : U = ⋃ (i : ℕ) (_ : Bvec i ⊆ U), Bvec i := by
              ext x; simp only [mem_iUnion]; constructor
              · intro hx
                obtain ⟨V, hVB, hxV, hVU⟩ := hB_basis.isOpen_iff.mp hU x hx
                obtain ⟨i, hi⟩ := henumB_surj ⟨V, hVB⟩
                have hBi : Bvec i = V := congrArg Subtype.val hi
                exact ⟨i, hBi ▸ hVU, hBi ▸ hxV⟩
              · rintro ⟨i, hsub, hxi⟩; exact hsub hxi
            change @MeasurableSet _ mG (Sum.inl '' U)
            rw [hU_eq, Set.image_iUnion]
            refine @MeasurableSet.iUnion _ _ mG _ _ fun i => ?_
            rw [Set.image_iUnion]
            refine @MeasurableSet.iUnion _ _ mG _ _ fun _ => ?_
            refine MeasurableSpace.measurableSet_generateFrom ?_
            obtain ⟨j, hj⟩ := henumE_surj (.atom (i + 1))
            exact ⟨j, by simp [A, hj, BoolAlgExpr.eval, B]⟩
          exact fun S hS => hle S hS
        exact hinl_gen _ hE.1
      · by_cases hr : Sum.inr () ∈ E
        · rw [if_pos hr]
          refine MeasurableSpace.measurableSet_generateFrom ?_
          obtain ⟨j, hj⟩ := henumE_surj (.atom 0)
          exact ⟨j, by simp [A, hj, BoolAlgExpr.eval, B]⟩
        · rw [if_neg hr]
          exact @MeasurableSet.empty _ mG

/-- Two-sided `(ε, δ)`-indistinguishability holds on all measurable sets iff it holds on a
countable generating algebra `A`. -/
lemma twoSidedIndist_iff_algebra {Y : Type*} [mY : MeasurableSpace Y]
    (A : ℕ → Set Y) (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_empty : ∃ j, A j = ∅)
    (hA_compl : ∀ j, ∃ k, A k = (A j)ᶜ)
    (hA_union : ∀ j₁ j₂, ∃ k, A k = A j₁ ∪ A j₂)
    (hgen : MeasurableSpace.generateFrom (range A) = mY)
    {ε δ : ℝ} (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    TwoSidedIndist ε δ μ ν ↔
    ∀ j : ℕ, μ.real (A j) ≤ Real.exp ε * ν.real (A j) + δ ∧
             ν.real (A j) ≤ Real.exp ε * μ.real (A j) + δ := by
  constructor
  · intro h j; exact h (A j) (hA_meas j)
  · intro h E hE
    have hside : ∀ (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        (∀ j, μ₁.real (A j) ≤ Real.exp ε * μ₂.real (A j) + δ) →
        μ₁.real E ≤ Real.exp ε * μ₂.real E + δ := by
      intro μ₁ μ₂ _ _ hA12
      by_contra hlt
      push_neg at hlt
      set gap : ℝ := μ₁.real E - (Real.exp ε * μ₂.real E + δ)
      have hgap : 0 < gap := by dsimp only [gap]; linarith
      haveI : IsFiniteMeasure (μ₁ + μ₂) := inferInstance
      have hC : 0 < 1 + Real.exp ε := by positivity
      obtain ⟨j, hj⟩ := caratheodory_approx A hA_meas hA_empty hA_compl hA_union hgen
        (μ₁ + μ₂) E hE (gap / (1 + Real.exp ε)) (div_pos hgap hC)
      have hdiff1 : |μ₁.real E - μ₁.real (A j)| ≤ μ₁.real (symmDiff E (A j)) := by
        have h1 : μ₁.real E ≤ μ₁.real (A j) + μ₁.real (symmDiff E (A j)) := by
          have hsub : E ⊆ A j ∪ symmDiff E (A j) := fun x hx => by
            by_cases hxa : x ∈ A j; exact Or.inl hxa; exact Or.inr (Or.inl ⟨hx, hxa⟩)
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have h2 : μ₁.real (A j) ≤ μ₁.real E + μ₁.real (symmDiff E (A j)) := by
          have hsub : A j ⊆ E ∪ symmDiff E (A j) := fun x hx => by
            by_cases hxe : x ∈ E; exact Or.inl hxe; exact Or.inr (Or.inr ⟨hx, hxe⟩)
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hdiff2 : |μ₂.real E - μ₂.real (A j)| ≤ μ₂.real (symmDiff E (A j)) := by
        have h1 : μ₂.real E ≤ μ₂.real (A j) + μ₂.real (symmDiff E (A j)) := by
          have hsub : E ⊆ A j ∪ symmDiff E (A j) := fun x hx => by
            by_cases hxa : x ∈ A j; exact Or.inl hxa; exact Or.inr (Or.inl ⟨hx, hxa⟩)
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have h2 : μ₂.real (A j) ≤ μ₂.real E + μ₂.real (symmDiff E (A j)) := by
          have hsub : A j ⊆ E ∪ symmDiff E (A j) := fun x hx => by
            by_cases hxe : x ∈ E; exact Or.inl hxe; exact Or.inr (Or.inr ⟨hx, hxe⟩)
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hsum_meas : (μ₁ + μ₂).real (symmDiff E (A j)) =
          μ₁.real (symmDiff E (A j)) + μ₂.real (symmDiff E (A j)) := by
        simp [Measure.real_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)]
      have hbound : μ₁.real E - Real.exp ε * μ₂.real E - δ ≤
          (1 + Real.exp ε) * (μ₁ + μ₂).real (symmDiff E (A j)) := by
        have h1 := (abs_le.mp hdiff1).2
        have h2 := (abs_le.mp hdiff2).1
        have hj12 := hA12 j
        have he : 0 ≤ Real.exp ε := (Real.exp_pos ε).le
        have hnn1 : 0 ≤ μ₁.real (symmDiff E (A j)) := measureReal_nonneg
        have hnn2 : 0 ≤ μ₂.real (symmDiff E (A j)) := measureReal_nonneg
        rw [hsum_meas]
        nlinarith
      have hstrict : (1 + Real.exp ε) * (μ₁ + μ₂).real (symmDiff E (A j)) < gap := by
        have := mul_lt_mul_of_pos_left hj hC
        rwa [mul_div_cancel₀ _ hC.ne'] at this
      dsimp only [gap] at hstrict
      linarith
    exact ⟨hside μ ν (fun j => (h j).1), hside ν μ (fun j => (h j).2)⟩

/-- **Lemma 1 (Conditional Good-Seed Reduction, `lem:good-seed`)**:
For a public-seed `(ε, exp(-L))`-DP mechanism on seed space `R` with probability measure `ρ_R`
and conditional Markov kernel `κ : (Fin n → Vec d) → Kernel R (ReleaseOut d)`:
1. The event `{(D, D', r) | r ∈ 𝒢(D, D')}` is jointly measurable;
2. For every neighboring pair `(D, D')`, `ρ_R.real (𝒢(D, D')ᶜ) ≤ 2 * exp(-L / 2)`;
3. If `ρ_R = Measure.dirac r₀` is a point mass and `0 ≤ L`, then `r₀ ∈ 𝒢(D, D')`. -/
theorem good_seed_reduction {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {ε L : ℝ} (hL : 0 ≤ L)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (κ : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ D)]
    (hκ_joint : ∀ E : Set (ReleaseOut d), MeasurableSet E →
      Measurable (fun p : (Fin n → Vec d) × R => κ p.1 p.2 E))
    (hDP : IsDP ε (Real.exp (-L)) (jointReleaseMeasure ρ_R κ)) :
    MeasurableSet {p : (Fin n → Vec d) × (Fin n → Vec d) × R |
      p.2.2 ∈ goodSeeds ε L (fun D r => κ D r) p.1 p.2.1} ∧
    (∀ D D' : Fin n → Vec d, Neighboring D D' →
      ρ_R.real (goodSeeds ε L (fun D r => κ D r) D D')ᶜ ≤ 2 * Real.exp (-L / 2)) ∧
    (∀ (r₀ : R), ρ_R = Measure.dirac r₀ →
      ∀ D D' : Fin n → Vec d, Neighboring D D' → r₀ ∈ goodSeeds ε L (fun D r => κ D r) D D') := by
  obtain ⟨A, hA_meas, hA_empty, hA_compl, hA_union, hgen⟩ :=
    exists_countable_generating_algebra d
  have hreal_meas : ∀ j : ℕ,
      Measurable (fun p : (Fin n → Vec d) × R => (κ p.1 p.2).real (A j)) := fun j =>
    ENNReal.measurable_toReal.comp (hκ_joint (A j) (hA_meas j))
  -- Part 1: Joint measurability via countable intersection over A j
  have hjoint_meas : MeasurableSet {p : (Fin n → Vec d) × (Fin n → Vec d) × R |
      p.2.2 ∈ goodSeeds ε L (fun D r => κ D r) p.1 p.2.1} := by
    have heq : {p : (Fin n → Vec d) × (Fin n → Vec d) × R |
        p.2.2 ∈ goodSeeds ε L (fun D r => κ D r) p.1 p.2.1} =
        ⋂ j : ℕ,
          ({p | (κ p.1 p.2.2).real (A j) ≤ Real.exp ε * (κ p.2.1 p.2.2).real (A j) + Real.exp (-L / 2)} ∩
           {p | (κ p.2.1 p.2.2).real (A j) ≤ Real.exp ε * (κ p.1 p.2.2).real (A j) + Real.exp (-L / 2)}) := by
      ext ⟨D, D', r⟩
      simp only [mem_setOf_eq, goodSeeds, mem_iInter, mem_inter_iff]
      exact twoSidedIndist_iff_algebra A hA_meas hA_empty hA_compl hA_union hgen (κ D r) (κ D' r)
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.inter ?_ ?_
    · have hm1 : Measurable (fun p : (Fin n → Vec d) × (Fin n → Vec d) × R => (κ p.1 p.2.2).real (A j)) :=
        (hreal_meas j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun p : (Fin n → Vec d) × (Fin n → Vec d) × R => (κ p.2.1 p.2.2).real (A j)) :=
        (hreal_meas j).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
      exact measurableSet_le hm1 ((measurable_const.mul hm2).add measurable_const)
    · have hm1 : Measurable (fun p : (Fin n → Vec d) × (Fin n → Vec d) × R => (κ p.1 p.2.2).real (A j)) :=
        (hreal_meas j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun p : (Fin n → Vec d) × (Fin n → Vec d) × R => (κ p.2.1 p.2.2).real (A j)) :=
        (hreal_meas j).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
      exact measurableSet_le hm2 ((measurable_const.mul hm1).add measurable_const)
  -- Helper for one-sided excess bound: ρ_R.real {r | ∃ j, (κ D r).real (A j) > e^ε * (κ D' r).real (A j) + e^(-L/2)} ≤ e^(-L/2)
  have honesided : ∀ D D' : Fin n → Vec d, Neighboring D D' →
      ρ_R.real {r : R | ∃ j : ℕ,
        Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} ≤
      Real.exp (-L / 2) := by
    intro D D' hnb
    -- Define diff j r := max 0 ((κ D r).real (A j) - e^ε * (κ D' r).real (A j))
    let diff : ℕ → R → ℝ := fun j r => max 0 ((κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j))
    have hdiff_meas : ∀ j, Measurable (diff j) := fun j =>
      measurable_const.max
        (((hreal_meas j).comp (measurable_const.prodMk measurable_id)).sub
          (measurable_const.mul ((hreal_meas j).comp (measurable_const.prodMk measurable_id))))
    -- Partial maximum E_m(r) := Finset.sup' or ⨆ j < m, ENNReal.ofReal (diff j r)
    let Em : ℕ → R → ℝ := fun m r => (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j => diff j r)
    have hEm_meas : ∀ m, Measurable (Em m) := by
      intro m
      induction m with
      | zero => simpa [Em] using hdiff_meas 0
      | succ k ih =>
        have heq : Em (k + 1) = fun r => max (Em k r) (diff (k + 1) r) := by
          ext r; simp [Em, Finset.range_add_one, Finset.sup'_insert, max_comm]
        rw [heq]; exact ih.max (hdiff_meas (k + 1))
    have hEm_nonneg : ∀ m r, 0 ≤ Em m r := fun m r =>
      le_trans (le_max_left 0 _) (Finset.le_sup' (fun j => diff j r) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    -- For each m, construct Borel event S_m ⊆ R × ReleaseOut d selecting first maximizing j ≤ m with diff j r > 0
    have hEm_int_le : ∀ m : ℕ, ∫⁻ r, ENNReal.ofReal (Em m r) ∂ρ_R ≤ ENNReal.ofReal (Real.exp (-L)) := by
      intro m
      -- Disjoint measurable partition B j = {r | diff j r = Em m r ∧ 0 < Em m r ∧ ∀ i < j, diff i r < Em m r}
      let B : ℕ → Set R := fun j =>
        {r : R | diff j r = Em m r ∧ 0 < Em m r ∧ ∀ i < j, diff i r < Em m r}
      have hB_meas : ∀ j, MeasurableSet (B j) := by
        intro j
        have h1 : MeasurableSet {r : R | diff j r = Em m r} :=
          measurableSet_eq_fun (hdiff_meas j) (hEm_meas m)
        have h2 : MeasurableSet {r : R | 0 < Em m r} :=
          measurableSet_lt measurable_const (hEm_meas m)
        have h3 : MeasurableSet {r : R | ∀ i < j, diff i r < Em m r} := by
          have : {r : R | ∀ i < j, diff i r < Em m r} =
              ⋂ i : Fin j, {r : R | diff i.1 r < Em m r} := by
            ext r; simp [Fin.forall_iff]
          rw [this]
          exact MeasurableSet.iInter fun i => measurableSet_lt (hdiff_meas i.1) (hEm_meas m)
        exact h1.inter (h2.inter h3)
      have hB_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
        intro j₁ j₂ hne
        rw [Set.disjoint_left]
        intro r hr1 hr2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hr2.2.2 j₁ hlt, hr1.1]
        · linarith [hr1.2.2 j₂ hgt, hr2.1]
      let Sm : Set (R × ReleaseOut d) := ⋃ j ∈ Finset.range (m + 1), B j ×ˢ A j
      have hSm_meas : MeasurableSet Sm :=
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hB_meas j).prod (hA_meas j)
      -- For each r, section Prod.mk r ⁻¹' Sm is A j if r ∈ B j (unique j ≤ m), else ∅
      have hsec : ∀ r : R, ∀ D₀ : Fin n → Vec d,
          κ D₀ r (Prod.mk r ⁻¹' Sm) = ∑ j ∈ Finset.range (m + 1), Set.indicator (B j) (fun _ => κ D₀ r (A j)) r := by
        intro r D₀
        by_cases hpos : ∃ j ∈ Finset.range (m + 1), r ∈ B j
        · obtain ⟨j, hj, hrj⟩ := hpos
          have hpre : Prod.mk r ⁻¹' Sm = A j := by
            ext y
            simp only [Sm, mem_preimage, mem_iUnion, mem_prod]
            constructor
            · rintro ⟨j', hj', hrj', hy⟩
              have heq : j' = j := by
                by_contra hne
                exact Set.disjoint_left.mp (hB_disj j' j hne) hrj' hrj
              rwa [heq] at hy
            · intro hy; exact ⟨j, hj, hrj, hy⟩
          rw [hpre, Finset.sum_eq_single j]
          · simp [Set.indicator_of_mem hrj]
          · intro j' _ hne
            have hnot : r ∉ B j' := fun hrj' => Set.disjoint_left.mp (hB_disj j' j hne) hrj' hrj
            simp [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hj hnot
        · push_neg at hpos
          have hpre : Prod.mk r ⁻¹' Sm = ∅ := by
            ext y; simp only [Sm, mem_preimage, mem_iUnion, mem_prod, mem_empty_iff_false, iff_false]
            rintro ⟨j, hj, hrj, _⟩; exact hpos j hj hrj
          rw [hpre, measure_empty, Finset.sum_eq_zero]
          intro j hj; simp [Set.indicator_of_notMem (hpos j hj)]
      -- Pointwise: Em m r ≤ (κ D r).real (sec r) - e^ε * (κ D' r).real (sec r) (in fact equal!)
      have hpt_eq : ∀ r : R,
          Em m r = (κ D r).real (Prod.mk r ⁻¹' Sm) - Real.exp ε * (κ D' r).real (Prod.mk r ⁻¹' Sm) := by
        intro r
        by_cases hpos : 0 < Em m r
        · -- There exists a smallest j ≤ m achieving Em m r
          have hex : ∃ j, j < m + 1 ∧ diff j r = Em m r := by
            obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j => diff j r)
            exact ⟨j, Finset.mem_range.mp hj, hjeq.symm⟩
          classical
          let j0 := Nat.find hex
          have hj0_spec := Nat.find_spec hex
          have hrB : r ∈ B j0 := by
            refine ⟨hj0_spec.2, hpos, fun i hi => ?_⟩
            have hle : diff i r ≤ Em m r :=
              Finset.le_sup' (fun j => diff j r) (Finset.mem_range.mpr (lt_trans hi hj0_spec.1))
            have hne : diff i r ≠ Em m r := fun heq =>
              Nat.find_min hex hi ⟨lt_trans hi hj0_spec.1, heq⟩
            exact lt_of_le_of_ne hle hne
          have hpre : Prod.mk r ⁻¹' Sm = A j0 := by
            ext y; simp only [Sm, mem_preimage, mem_iUnion, mem_prod]; constructor
            · rintro ⟨j', _, hrj', hy⟩
              have heq : j' = j0 := by
                by_contra hne; exact Set.disjoint_left.mp (hB_disj j' j0 hne) hrj' hrB
              rwa [heq] at hy
            · intro hy; exact ⟨j0, Finset.mem_range.mpr hj0_spec.1, hrB, hy⟩
          rw [hpre, ← hj0_spec.2]
          have hdpos : 0 < diff j0 r := by linarith [hj0_spec.2]
          dsimp only [diff] at hdpos ⊢
          rw [max_eq_right]
          by_contra hlt; push_neg at hlt; rw [max_eq_left hlt.le] at hdpos; exact lt_irrefl 0 hdpos
        · have h0 : Em m r = 0 := le_antisymm (not_lt.mp hpos) (hEm_nonneg m r)
          have hpre : Prod.mk r ⁻¹' Sm = ∅ := by
            ext y; simp only [Sm, mem_preimage, mem_iUnion, mem_prod, mem_empty_iff_false, iff_false]
            rintro ⟨j, _, hrj, _⟩; exact hpos hrj.2.1
          rw [h0, hpre, measureReal_empty, measureReal_empty, mul_zero, sub_zero]
      -- Integrate over ρ_R using compProd_apply and DP on Sm
      have hjoint_eq : ∀ D₀ : Fin n → Vec d,
          (jointReleaseMeasure ρ_R κ D₀).real Sm = ∫ r, (κ D₀ r).real (Prod.mk r ⁻¹' Sm) ∂ρ_R := by
        intro D₀
        unfold jointReleaseMeasure
        rw [Measure.real_def, Measure.compProd_apply hSm_meas]
        have hfin : ∀ r, κ D₀ r (Prod.mk r ⁻¹' Sm) ≠ ⊤ := fun r => measure_ne_top _ _
        have hmeas_sec : Measurable (fun r : R => (κ D₀ r).real (Prod.mk r ⁻¹' Sm)) := by
          have heq : (fun r : R => (κ D₀ r).real (Prod.mk r ⁻¹' Sm)) =
              fun r => ∑ j ∈ Finset.range (m + 1), Set.indicator (B j) (fun r => (κ D₀ r).real (A j)) r := by
            ext r
            rw [Measure.real_def, hsec r D₀, ENNReal.toReal_sum (fun j _ => by
              by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, measure_ne_top])]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, Measure.real_def]
          rw [heq]
          exact Finset.measurable_sum _ fun j _ =>
            ((hreal_meas j).comp (measurable_const.prodMk measurable_id)).indicator (hB_meas j)
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => measureReal_nonneg)
              hmeas_sec.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun r => ?_
        rw [Measure.real_def, ENNReal.ofReal_toReal (hfin r)]
      have hint_D : Integrable (fun r : R => (κ D r).real (Prod.mk r ⁻¹' Sm)) ρ_R := by
        have hmeas_sec : Measurable (fun r : R => (κ D r).real (Prod.mk r ⁻¹' Sm)) := by
          have heq : (fun r : R => (κ D r).real (Prod.mk r ⁻¹' Sm)) =
              fun r => ∑ j ∈ Finset.range (m + 1), Set.indicator (B j) (fun r => (κ D r).real (A j)) r := by
            ext r
            rw [Measure.real_def, hsec r D, ENNReal.toReal_sum (fun j _ => by
              by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, measure_ne_top])]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, Measure.real_def]
          rw [heq]
          exact Finset.measurable_sum _ fun j _ =>
            ((hreal_meas j).comp (measurable_const.prodMk measurable_id)).indicator (hB_meas j)
        exact Integrable.of_bound hmeas_sec.aestronglyMeasurable 1 (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
      have hint_D' : Integrable (fun r : R => (κ D' r).real (Prod.mk r ⁻¹' Sm)) ρ_R := by
        have hmeas_sec : Measurable (fun r : R => (κ D' r).real (Prod.mk r ⁻¹' Sm)) := by
          have heq : (fun r : R => (κ D' r).real (Prod.mk r ⁻¹' Sm)) =
              fun r => ∑ j ∈ Finset.range (m + 1), Set.indicator (B j) (fun r => (κ D' r).real (A j)) r := by
            ext r
            rw [Measure.real_def, hsec r D', ENNReal.toReal_sum (fun j _ => by
              by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, measure_ne_top])]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hr : r ∈ B j <;> simp [Set.indicator, hr, Measure.real_def]
          rw [heq]
          exact Finset.measurable_sum _ fun j _ =>
            ((hreal_meas j).comp (measurable_const.prodMk measurable_id)).indicator (hB_meas j)
        exact Integrable.of_bound hmeas_sec.aestronglyMeasurable 1 (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
      have hreal_int : ∫ r, Em m r ∂ρ_R ≤ Real.exp (-L) := by
        simp_rw [hpt_eq]
        rw [integral_sub hint_D (hint_D'.const_mul _), integral_const_mul,
            ← hjoint_eq D, ← hjoint_eq D']
        have hdp := hDP D D' hnb Sm hSm_meas
        linarith
      have hEm_int : Integrable (Em m) ρ_R := by
        refine (hint_D.sub (hint_D'.const_mul _)).congr (ae_of_all _ fun r => (hpt_eq r).symm)
      have hofReal := ofReal_integral_eq_lintegral_ofReal hEm_int (ae_of_all _ (hEm_nonneg m))
      rw [← hofReal]
      exact ENNReal.ofReal_le_ofReal hreal_int
    -- Monotone convergence: E(r) = ⨆ m, ENNReal.ofReal (Em m r) has lintegral ≤ ofReal (exp (-L))
    have hEm_mono : Monotone (fun m r => ENNReal.ofReal (Em m r)) := by
      intro m₁ m₂ h12 r
      refine ENNReal.ofReal_le_ofReal ?_
      refine Finset.sup'_le _ _ fun j hj => ?_
      exact Finset.le_sup' (fun j => diff j r) (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right h12 1)))
    have hsup_le : ∫⁻ r, (⨆ m : ℕ, ENNReal.ofReal (Em m r)) ∂ρ_R ≤ ENNReal.ofReal (Real.exp (-L)) := by
      have hsup := lintegral_iSup (μ := ρ_R) (fun m => ENNReal.measurable_ofReal.comp (hEm_meas m)) hEm_mono
      simp only [Function.comp_apply] at hsup
      rw [hsup]
      exact iSup_le hEm_int_le
    -- Markov's inequality at threshold exp(-L/2)
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := ρ_R)
      (Measurable.iSup fun m => ENNReal.measurable_ofReal.comp (hEm_meas m)).aemeasurable
      (ENNReal.ofReal (Real.exp (-L / 2)))
    have hsub : {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} ⊆
        {r : R | ENNReal.ofReal (Real.exp (-L / 2)) ≤ ⨆ m : ℕ, ENNReal.ofReal (Em m r)} := by
      rintro r ⟨j, hj⟩
      simp only [mem_setOf_eq]
      refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal (Em m r)) j)
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : diff j r ≤ Em j r :=
        Finset.le_sup' (fun i => diff i r) (Finset.mem_range.mpr (Nat.lt_succ_self j))
      have h2 : Real.exp (-L / 2) ≤ diff j r := le_trans hj.le (le_max_right _ _)
      linarith
    have henn_bound : ENNReal.ofReal (Real.exp (-L / 2)) *
        ρ_R {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} ≤
        ENNReal.ofReal (Real.exp (-L)) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmarkov.trans hsup_le)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
    have hexp_sq : Real.exp (-L) = Real.exp (-L / 2) * Real.exp (-L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_sq] at htoReal
    exact le_of_mul_le_mul_left htoReal (Real.exp_pos _)
  refine ⟨hjoint_meas, ?_, ?_⟩
  · -- Part 2: Bad-seed bound ≤ 2 * exp(-L/2)
    intro D D' hnb
    have hcov : (goodSeeds ε L (fun D r => κ D r) D D')ᶜ ⊆
        {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} ∪
        {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D' r).real (A j) - Real.exp ε * (κ D r).real (A j)} := by
      intro r hr
      simp only [mem_compl_iff, goodSeeds, mem_setOf_eq] at hr
      rw [twoSidedIndist_iff_algebra A hA_meas hA_empty hA_compl hA_union hgen (κ D r) (κ D' r)] at hr
      push_neg at hr
      obtain ⟨j, hj⟩ := hr
      by_cases h1 : (κ D r).real (A j) ≤ Real.exp ε * (κ D' r).real (A j) + Real.exp (-L / 2)
      · exact Or.inr ⟨j, by linarith [hj h1]⟩
      · exact Or.inl ⟨j, by linarith⟩
    calc ρ_R.real (goodSeeds ε L (fun D r => κ D r) D D')ᶜ
        ≤ ρ_R.real ({r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} ∪
                    {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D' r).real (A j) - Real.exp ε * (κ D r).real (A j)}) :=
          measureReal_mono hcov
      _ ≤ ρ_R.real {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D r).real (A j) - Real.exp ε * (κ D' r).real (A j)} +
          ρ_R.real {r : R | ∃ j : ℕ, Real.exp (-L / 2) < (κ D' r).real (A j) - Real.exp ε * (κ D r).real (A j)} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-L / 2) + Real.exp (-L / 2) :=
          add_le_add (honesided D D' hnb) (honesided D' D hnb.symm)
      _ = 2 * Real.exp (-L / 2) := by ring
  · -- Part 3: Constant seed ρ_R = dirac r₀
    intro r₀ hdirac D D' hnb E hE
    have hrect : ∀ D₀ : Fin n → Vec d,
        (jointReleaseMeasure ρ_R κ D₀).real (univ ×ˢ E) = (κ D₀ r₀).real E := by
      intro D₀
      unfold jointReleaseMeasure
      rw [Measure.real_def, Measure.compProd_apply (MeasurableSet.univ.prod hE), hdirac]
      have hpre : ∀ a : R, Prod.mk a ⁻¹' (univ ×ˢ E) = E := fun _ => by ext y; simp
      simp_rw [hpre]
      rw [lintegral_dirac' _ (ProbabilityTheory.Kernel.measurable_coe _ hE), Measure.real_def]
    have h1 := hDP D D' hnb (univ ×ˢ E) (MeasurableSet.univ.prod hE)
    have h2 := hDP D' D hnb.symm (univ ×ˢ E) (MeasurableSet.univ.prod hE)
    rw [hrect D, hrect D'] at h1 h2
    have hexp_le : Real.exp (-L) ≤ Real.exp (-L / 2) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Conditional passing-law indistinguishability transfer (Section 3, following Lemma 1):
on a good seed where `releaseMeasure p b V S_law L_law` and `releaseMeasure p' b' V' S_law L_law`
are two-sided `(ε, exp(-L/2))`-indistinguishable, if `L ≥ 64`, `exp(-L/16) ≤ ε ≤ 1`, and
`max p p' > exp(-L/8)`, then `p > 0`, `p' > 0`, `|log(p / p')| ≤ 2ε`, and the conditional
release laws given passing are two-sided `(3ε, exp(-L/3))`-indistinguishable. -/
theorem good_seed_conditional_passing_indist {d : ℕ}
    {ε L p p' : ℝ} {b b' : Vec d} {V V' : Mat d}
    (hL : 64 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hp' : 0 ≤ p' ∧ p' ≤ 1)
    (hmax : Real.exp (-L / 8) < max p p')
    (S_law : Measure ℝ) [IsProbabilityMeasure S_law]
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hgood : TwoSidedIndist ε (Real.exp (-L / 2))
      (releaseMeasure p b V S_law L_law) (releaseMeasure p' b' V' S_law L_law)) :
    0 < p ∧ 0 < p' ∧ |Real.log (p / p')| ≤ 2 * ε ∧
    TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) (S_law.prod L_law))
      (Measure.map (fun sx : ℝ × Vec d => b' + sx.1 • ((CFC.sqrt V').mulVec sx.2)) (S_law.prod L_law)) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  -- Helper: measure of Sum.inl '' E under releaseMeasure q c W is q * (passingLaw c W).real E
  let passLaw : Vec d → Mat d → Measure (Vec d) := fun c W =>
    Measure.map (fun sx : ℝ × Vec d => c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) (S_law.prod L_law)
  have hpass_prob : ∀ c W, IsProbabilityMeasure (passLaw c W) := by
    intro c W
    have hm : Measurable (fun sx : ℝ × Vec d => c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) :=
      measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hinl_meas : ∀ E : Set (Vec d), MeasurableSet E → MeasurableSet (Sum.inl '' E : Set (ReleaseOut d)) := by
    intro E hE
    rw [measurableSet_sum_iff]
    refine ⟨?_, ?_⟩
    · have : (Sum.inl : Vec d → ReleaseOut d) ⁻¹' (Sum.inl '' E) = E := by ext x; simp
      rw [this]; exact hE
    · have : (Sum.inr : Unit → ReleaseOut d) ⁻¹' (Sum.inl '' E) = ∅ := by ext u; simp
      rw [this]; exact MeasurableSet.empty
  have hrel_inl : ∀ (q : ℝ) (hq : 0 ≤ q) (c : Vec d) (W : Mat d) (E : Set (Vec d)) (hE : MeasurableSet E),
      (releaseMeasure q c W S_law L_law).real (Sum.inl '' E) = q * (passLaw c W).real E := by
    intro q hq c W E hE
    unfold releaseMeasure
    have hmap_f : Measurable (fun sx : ℝ × Vec d => (Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) : ReleaseOut d)) :=
      measurable_inl.comp (measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
    have hdirac0 : (Measure.dirac (Sum.inr ()) : Measure (ReleaseOut d)) (Sum.inl '' E) = 0 := by
      rw [Measure.dirac_apply' _ (hinl_meas E hE)]
      simp
    have hpre : (fun sx : ℝ × Vec d => (Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) : ReleaseOut d)) ⁻¹'
        (Sum.inl '' E) = (fun sx : ℝ × Vec d => c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) ⁻¹' E := by
      ext sx; simp
    have hpass_m : Measurable (fun sx : ℝ × Vec d => c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) :=
      measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
    rw [Measure.real_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hdirac0,
        smul_zero, zero_add, Measure.map_apply hmap_f (hinl_meas E hE), hpre,
        ← Measure.map_apply hpass_m hE, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hq, Measure.real_def]
  -- Evaluate hgood on Sum.inl '' univ to get p ≤ e^ε p' + e^(-L/2) and p' ≤ e^ε p + e^(-L/2)
  have hp_dp1 : p ≤ Real.exp ε * p' + Real.exp (-L / 2) := by
    have h := (hgood (Sum.inl '' univ) (hinl_meas univ MeasurableSet.univ)).1
    rw [hrel_inl p hp.1 b V univ MeasurableSet.univ,
        hrel_inl p' hp'.1 b' V' univ MeasurableSet.univ] at h
    haveI := hpass_prob b V; haveI := hpass_prob b' V'
    simpa [Measure.real_def] using h
  have hp_dp2 : p' ≤ Real.exp ε * p + Real.exp (-L / 2) := by
    have h := (hgood (Sum.inl '' univ) (hinl_meas univ MeasurableSet.univ)).2
    rw [hrel_inl p hp.1 b V univ MeasurableSet.univ,
        hrel_inl p' hp'.1 b' V' univ MeasurableSet.univ] at h
    haveI := hpass_prob b V; haveI := hpass_prob b' V'
    simpa [Measure.real_def] using h
  -- Both p, p' ≥ (1/(2e)) * exp(-L/8) > 0
  have hlower_both : ∀ q₁ q₂ : ℝ, Real.exp (-L / 8) < q₁ → q₁ ≤ Real.exp ε * q₂ + Real.exp (-L / 2) →
      (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ q₂ := by
    intro q₁ q₂ hq1 hdp
    have hhalf : Real.exp (-L / 2) ≤ (1 / 2) * Real.exp (-L / 8) := by
      have h1 : Real.exp (-3 * L / 8) ≤ 1 / 2 := by
        have h24 : Real.exp (-24) ≤ 1 / 2 := by
          have : (2 : ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp (24 : ℝ)]
          rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos this
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) h24
      have hmul : Real.exp (-L / 2) = Real.exp (-3 * L / 8) * Real.exp (-L / 8) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hmul]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h1 : (1 / 2) * Real.exp (-L / 8) ≤ Real.exp ε * q₂ := by linarith
    have h2 : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε_hi
    have hq2_nn : 0 ≤ q₂ := by
      by_contra hneg; push_neg at hneg
      have : Real.exp ε * q₂ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      linarith [Real.exp_pos (-L / 8)]
    have h3 : (1 / 2) * Real.exp (-L / 8) ≤ Real.exp 1 * q₂ :=
      le_trans h1 (mul_le_mul_of_nonneg_right h2 hq2_nn)
    have hdiv : ((1 / 2) * Real.exp (-L / 8)) / Real.exp 1 ≤ q₂ :=
      (div_le_iff₀' (Real.exp_pos 1)).mpr h3
    have hrew : (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) =
        ((1 / 2) * Real.exp (-L / 8)) / Real.exp 1 := by ring
    linarith
  have hp_lo : (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ p ∧
               (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ p' := by
    have hhalf : (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ Real.exp (-L / 8) := by
      have h2e : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : 1 / (2 * Real.exp 1) ≤ 1 := div_le_one_of_le₀ h2e (by positivity)
      nlinarith [Real.exp_pos (-L / 8)]
    rcases lt_max_iff.mp hmax with hp_gt | hp'_gt
    · exact ⟨le_trans hhalf hp_gt.le, hlower_both p p' hp_gt hp_dp1⟩
    · exact ⟨hlower_both p' p hp'_gt hp_dp2, le_trans hhalf hp'_gt.le⟩
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo.1
  have hp'_pos : 0 < p' := lt_of_lt_of_le (by positivity) hp_lo.2
  -- Key numerical inequality: 2e * exp(-3L/8) ≤ exp(-L/16) ≤ ε and ≤ exp(-L/3) for L ≥ 64
  have h2e : 2 * Real.exp 1 ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
  have h2e_bound1 : 2 * Real.exp 1 * Real.exp (-3 * L / 8) ≤ Real.exp (-L / 16) := by
    calc 2 * Real.exp 1 * Real.exp (-3 * L / 8)
        ≤ Real.exp 2 * Real.exp (-3 * L / 8) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (2 - 3 * L / 8) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-L / 16) := Real.exp_le_exp.mpr (by linarith)
  have h2e_bound2 : 2 * Real.exp 1 * Real.exp (-3 * L / 8) ≤ Real.exp (-L / 3) := by
    calc 2 * Real.exp 1 * Real.exp (-3 * L / 8)
        ≤ Real.exp 2 * Real.exp (-3 * L / 8) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (2 - 3 * L / 8) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-L / 3) := Real.exp_le_exp.mpr (by linarith)
  -- Ratio bound: p / p' ≤ exp(2ε) and p' / p ≤ exp(2ε)
  have hratio : ∀ q₁ q₂ : ℝ, (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ q₂ →
      q₁ ≤ Real.exp ε * q₂ + Real.exp (-L / 2) → q₁ / q₂ ≤ Real.exp (2 * ε) := by
    intro q₁ q₂ hq2 hdp
    have hq2_pos : 0 < q₂ := lt_of_lt_of_le (by positivity) hq2
    rw [div_le_iff₀ hq2_pos]
    have herr : Real.exp (-L / 2) ≤ ε * q₂ := by
      have h1 : Real.exp (-L / 2) = 2 * Real.exp 1 * Real.exp (-3 * L / 8) *
          ((1 / (2 * Real.exp 1)) * Real.exp (-L / 8)) := by
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hexp : Real.exp (-3 * L / 8) * Real.exp (-L / 8) = Real.exp (-L / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; field_simp [he]
      rw [h1]
      exact mul_le_mul (le_trans h2e_bound1 hε_lo) hq2 (by positivity) hε_pos.le
    have hexp2 : Real.exp ε + ε ≤ Real.exp (2 * ε) := by
      have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
      have h2 : 1 ≤ Real.exp ε := Real.one_le_exp hε_pos.le
      have h3 : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [← Real.exp_add]; congr 1; ring
      rw [h3]; nlinarith
    nlinarith
  have hlog_bound : |Real.log (p / p')| ≤ 2 * ε := by
    have h1 : p / p' ≤ Real.exp (2 * ε) := hratio p p' hp_lo.2 hp_dp1
    have h2 : p' / p ≤ Real.exp (2 * ε) := hratio p' p hp_lo.1 hp_dp2
    rw [abs_le]
    constructor
    · have hlog2 : Real.log (p' / p) ≤ 2 * ε := by
        have := Real.log_le_log (div_pos hp'_pos hp_pos) h2
        rwa [Real.log_exp] at this
      rw [Real.log_div hp_pos.ne' hp'_pos.ne']
      rw [Real.log_div hp'_pos.ne' hp_pos.ne'] at hlog2
      linarith
    · have := Real.log_le_log (div_pos hp_pos hp'_pos) h1
      rwa [Real.log_exp] at this
  refine ⟨hp_pos, hp'_pos, hlog_bound, ?_⟩
  -- Two-sided (3ε, exp(-L/3))-indistinguishability of passing laws
  intro E hE
  have hside : ∀ (q₁ q₂ : ℝ) (c₁ c₂ : Vec d) (W₁ W₂ : Mat d),
      0 ≤ q₁ → (1 / (2 * Real.exp 1)) * Real.exp (-L / 8) ≤ q₁ →
      q₂ / q₁ ≤ Real.exp (2 * ε) →
      q₁ * (passLaw c₁ W₁).real E ≤ Real.exp ε * (q₂ * (passLaw c₂ W₂).real E) + Real.exp (-L / 2) →
      (passLaw c₁ W₁).real E ≤ Real.exp (3 * ε) * (passLaw c₂ W₂).real E + Real.exp (-L / 3) := by
    intro q₁ q₂ c₁ c₂ W₁ W₂ _ hq1_lo hq21 hdp
    have hq1_pos : 0 < q₁ := lt_of_lt_of_le (by positivity) hq1_lo
    have hdiv : (passLaw c₁ W₁).real E ≤
        Real.exp ε * (q₂ / q₁) * (passLaw c₂ W₂).real E + Real.exp (-L / 2) / q₁ := by
      have h1 := (le_div_iff₀' hq1_pos).mpr hdp
      have h2 : (Real.exp ε * (q₂ * (passLaw c₂ W₂).real E) + Real.exp (-L / 2)) / q₁ =
          Real.exp ε * (q₂ / q₁) * (passLaw c₂ W₂).real E + Real.exp (-L / 2) / q₁ := by
        field_simp [hq1_pos.ne']
      linarith
    have hterm1 : Real.exp ε * (q₂ / q₁) ≤ Real.exp (3 * ε) := by
      calc Real.exp ε * (q₂ / q₁)
          ≤ Real.exp ε * Real.exp (2 * ε) := mul_le_mul_of_nonneg_left hq21 (Real.exp_pos _).le
        _ = Real.exp (3 * ε) := by rw [← Real.exp_add]; congr 1; ring
    have hterm2 : Real.exp (-L / 2) / q₁ ≤ Real.exp (-L / 3) := by
      rw [div_le_iff₀ hq1_pos]
      have h1 : Real.exp (-L / 2) = 2 * Real.exp 1 * Real.exp (-3 * L / 8) *
          ((1 / (2 * Real.exp 1)) * Real.exp (-L / 8)) := by
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hexp : Real.exp (-3 * L / 8) * Real.exp (-L / 8) = Real.exp (-L / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; field_simp [he]
      rw [h1]
      exact mul_le_mul h2e_bound2 hq1_lo (by positivity) (Real.exp_pos _).le
    have hnn : 0 ≤ (passLaw c₂ W₂).real E := measureReal_nonneg
    nlinarith
  have hg := hgood (Sum.inl '' E) (hinl_meas E hE)
  rw [hrel_inl p hp.1 b V E hE, hrel_inl p' hp'.1 b' V' E hE] at hg
  exact ⟨hside p p' b b' V V' hp.1 hp_lo.1 (hratio p' p hp_lo.1 hp_dp2) hg.1,
         hside p' p b' b V' V hp'.1 hp_lo.2 (hratio p p' hp_lo.2 hp_dp1) hg.2⟩

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
