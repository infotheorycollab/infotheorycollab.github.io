import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.LdpProtocols
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Finite-Alphabet Compression of Public-Coin SI `ε`-LDP Protocols (Remark 1)

Formalizes:
- **Finite-dimensional barycenter & Carathéodory theorem** (`integral_mem_convexHull`,
  `caratheodory_integral`, `caratheodory_tsum`) for arbitrary probability spaces `(Ω, μ)` and
  countable discrete laws.
- **General public-coin SI/NI `ε`-LDP protocols** (`GeneralPublicCoinSIProtocol`) with arbitrary
  public-randomness probability space `(U, μ)` and countable discrete message alphabet `Z`.
- **Remark 1 (`finite_alphabet_compression`)**: Any `n`-user general public-coin SI `ε`-LDP
  protocol compresses without loss of normalization, `ε`-LDP ratios, user count `n`, or any
  decision probability `ℙ_P(ψ = b)` to a finite `PublicCoinSIProtocol k n ε (Fin mU) (Fin mZ)`
  with `mU ≤ k^(2n) + 1` and `mZ ≤ k^2 (1 + k^(2(n-1))) + 1` (for `n ≥ 1`).
- **Equivalence of sample complexities**: `generalAchievableSI_iff_achievableSI`,
  `nSI_general_eq_nSI`, `nSI_general_le_nNI_general`, `nNI_general_le_nNI`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators Topology
open MeasureTheory InfoTheory

/-! ### Part 1: Finite-Dimensional Barycenter & Carathéodory Theorems -/

section Barycenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Core induction: if `g : Ω → E` is integrable on a probability space `(Ω, μ)`, takes values
    `μ`-a.e. in `S ⊆ V` (a submodule of `E`), and has `∫ g ∂μ = 0`, then `0 ∈ convexHull ℝ S`. -/
private lemma zero_mem_convexHull_of_integral_eq_zero_aux :
    ∀ (d : ℕ) (V : Submodule ℝ E) (_ : Module.finrank ℝ V ≤ d)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {S : Set E} (_ : S ⊆ (V : Set E)) {g : Ω → E}
      (_ : Integrable g μ) (_ : ∀ᵐ ω ∂μ, g ω ∈ S) (_ : ∫ ω, g ω ∂μ = 0),
      (0 : E) ∈ convexHull ℝ S
  | 0, V, hd, Ω, _, μ, _, S, hSV, g, hg_int, hgS, hg0 => by
      have hV0 : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      obtain ⟨ω, hω⟩ := hgS.exists
      have hgω0 : g ω = 0 := by
        have : g ω ∈ (V : Set E) := hSV hω
        rw [hV0] at this
        exact this
      rw [← hgω0]
      exact subset_convexHull ℝ S hω
  | d + 1, V, hd, Ω, _, μ, _, S, hSV, g, hg_int, hgS, hg0 => by
      by_cases h0 : (0 : E) ∈ convexHull ℝ S
      · exact h0
      · -- Lift `C = convexHull ℝ S` into the finite-dimensional normed space `V`.
        let C : Set V := (V.subtype) ⁻¹' (convexHull ℝ S)
        have hC_conv : Convex ℝ C := (convex_convexHull ℝ S).linear_preimage V.subtype
        have h0C : (0 : V) ∉ C := by simpa [C] using h0
        obtain ⟨ω₀, hω₀⟩ := hgS.exists
        have hC_ne : C.Nonempty :=
          ⟨⟨g ω₀, hSV hω₀⟩, by simpa [C] using subset_convexHull ℝ S hω₀⟩
        -- Obtain a nonzero continuous linear functional `L : V →L[ℝ] ℝ` with `0 ≤ L y` on `C`.
        have hex_L : ∃ L : V →L[ℝ] ℝ, L ≠ 0 ∧ ∀ y ∈ C, 0 ≤ L y := by
          by_cases hspan : affineSpan ℝ C = ⊤
          · -- Full affine span in `V`: `interior C` is nonempty!
            have hint_ne : (interior C).Nonempty := by
              have hi := hC_ne.intrinsicInterior hC_conv
              rw [intrinsicInterior, hspan] at hi
              obtain ⟨x, y, hy, rfl⟩ := hi
              let e : (⊤ : AffineSubspace ℝ V) ≃ₜ V :=
                { toFun := Subtype.val
                  invFun := fun v => ⟨v, trivial⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun _ => rfl
                  continuous_toFun := continuous_subtype_val
                  continuous_invFun := continuous_id.subtype_mk _ }
              have hopen : IsOpen (e '' (interior (e ⁻¹' C))) := e.isOpenMap _ isOpen_interior
              have hsub : e '' (interior (e ⁻¹' C)) ⊆ C := by
                rintro _ ⟨z, hz, rfl⟩
                have hz' : z ∈ e ⁻¹' C := interior_subset hz
                exact hz'
              exact ⟨e y, interior_maximal hsub hopen ⟨y, hy, rfl⟩⟩
            have h0_not_int : (0 : V) ∉ interior C := fun h => h0C (interior_subset h)
            obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior h0_not_int
            -- `hL : ∀ x ∈ interior C, L x < L 0 = 0`, so `-L` is nonnegative on `C` and nonzero.
            refine ⟨-L, ?_, ?_⟩
            · intro hneg
              obtain ⟨y, hy⟩ := hint_ne
              have h1 := hL y hy
              have hL0 : L = 0 := neg_eq_zero.mp hneg
              simp [hL0] at h1
            · intro y hy
              have hy_cl : y ∈ closure (interior C) := by
                rw [hC_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne]
                exact subset_closure hy
              have hle : L y ≤ 0 := by
                have hclosed : IsClosed {z : V | L z ≤ 0} := isClosed_le L.continuous continuous_const
                have hsub : interior C ⊆ {z : V | L z ≤ 0} := fun z hz => by
                  have := hL z hz; simp at this; exact this.le
                exact closure_minimal hsub hclosed hy_cl
              simp only [neg_apply, neg_nonneg]
              exact hle
          · -- Proper affine span in `V`: pick a nonzero functional vanishing on its direction!
            let A := affineSpan ℝ C
            have hdir_ne : A.direction ≠ ⊤ := by
              intro htop
              apply hspan
              obtain ⟨y, hy⟩ := hC_ne
              have hyA : y ∈ A := subset_affineSpan ℝ C hy
              ext z
              simp only [AffineSubspace.mem_top, iff_true]
              have hsub : z -ᵥ y ∈ A.direction := by rw [htop]; trivial
              have := AffineSubspace.vadd_mem_of_mem_direction hsub hyA
              simpa using this
            obtain ⟨f, hf_ne, hf_ker⟩ : ∃ f : V →ₗ[ℝ] ℝ, f ≠ 0 ∧ A.direction ≤ LinearMap.ker f := by
              obtain ⟨v, hv⟩ : ∃ v : V, v ∉ A.direction := by
                by_contra hall; push Not at hall
                exact hdir_ne (eq_top_iff.mpr fun x _ => hall x)
              obtain ⟨f, hfv, hf_ker⟩ := Submodule.exists_le_ker_of_notMem hv
              exact ⟨f, fun h0 => by simp [h0] at hfv, hf_ker⟩
            let L : V →L[ℝ] ℝ := f.toContinuousLinearMap
            have hL_ne : L ≠ 0 := by
              intro h0; apply hf_ne; ext x; exact congrArg (fun T => T x) h0
            obtain ⟨y₀, hy₀⟩ := hC_ne
            have hconst : ∀ y ∈ C, L y = L y₀ := by
              intro y hy
              have hsub : y - y₀ ∈ A.direction := by
                have := AffineSubspace.vsub_mem_direction
                  (subset_affineSpan ℝ C hy) (subset_affineSpan ℝ C hy₀)
                simpa [vsub_eq_sub] using this
              have hker : f (y - y₀) = 0 := hf_ker hsub
              have : L y - L y₀ = 0 := by simpa [L, map_sub] using hker
              linarith
            by_cases hLy0 : 0 ≤ L y₀
            · exact ⟨L, hL_ne, fun y hy => by rw [hconst y hy]; exact hLy0⟩
            · exact ⟨-L, neg_ne_zero.mpr hL_ne, fun y hy => by
                simp only [neg_apply, neg_nonneg]
                rw [hconst y hy]; linarith⟩
        obtain ⟨L, hL_ne, hL_nonneg⟩ := hex_L
        -- Extend `L : V →L[ℝ] ℝ` to `L_ext : E →L[ℝ] ℝ` using a linear projection onto `V`.
        obtain ⟨p, hp⟩ := Submodule.exists_isCompl V
        let proj : E →ₗ[ℝ] V := Submodule.projectionOnto V p hp
        let L_ext : E →L[ℝ] ℝ := (L.toLinearMap.comp proj).toContinuousLinearMap
        have hL_ext_eq : ∀ v : V, L_ext (v : E) = L v := fun v => by
          change L (Submodule.projectionOnto V p hp (v : E)) = L v
          rw [Submodule.projectionOnto_apply_left hp v]
        -- Since `g ω ∈ S ⊆ C` a.e., `0 ≤ L_ext (g ω)` a.e.
        have hLg_nonneg : 0 ≤ᵐ[μ] (fun ω => L_ext (g ω)) := by
          filter_upwards [hgS] with ω hω
          have hmem : (⟨g ω, hSV hω⟩ : V) ∈ C := by simpa [C] using subset_convexHull ℝ S hω
          have h1 := hL_nonneg ⟨g ω, hSV hω⟩ hmem
          have h2 := hL_ext_eq ⟨g ω, hSV hω⟩
          exact h2.symm ▸ h1
        -- And `∫ ω, L_ext (g ω) ∂μ = L_ext (∫ g ∂μ) = L_ext 0 = 0`.
        have hLg_int : Integrable (fun ω => L_ext (g ω)) μ := L_ext.integrable_comp hg_int
        have hLg_zero_int : ∫ ω, L_ext (g ω) ∂μ = 0 := by
          rw [L_ext.integral_comp_comm hg_int, hg0, map_zero]
        have hLg_ae_zero : (fun ω => L_ext (g ω)) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hLg_nonneg hLg_int).mp hLg_zero_int
        -- Restrict to `W = V ⊓ ker L_ext`, which has strictly smaller `finrank`!
        let W : Submodule ℝ E := V ⊓ LinearMap.ker L_ext.toLinearMap
        have hW_lt : W < V := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          apply hL_ne
          ext v
          have hvW : (v : E) ∈ W := by rw [heq]; exact v.2
          have hvker : L_ext (v : E) = 0 := hvW.2
          simpa [hL_ext_eq] using hvker
        have hW_fin : Module.finrank ℝ W ≤ d := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hW_lt
          omega
        let S' : Set E := S ∩ (W : Set E)
        have hS'_sub : S' ⊆ (W : Set E) := Set.inter_subset_right
        have hgS' : ∀ᵐ ω ∂μ, g ω ∈ S' := by
          filter_upwards [hgS, hLg_ae_zero] with ω hωS hω0
          exact ⟨hωS, hSV hωS, hω0⟩
        have h0_in_S' : (0 : E) ∈ convexHull ℝ S' :=
          zero_mem_convexHull_of_integral_eq_zero_aux d W hW_fin hS'_sub hg_int hgS' hg0
        exact convexHull_mono Set.inter_subset_left h0_in_S'

/-- **Finite-Dimensional Barycenter Theorem**: For any probability space `(Ω, μ)` and any
    integrable `f : Ω → E` into a finite-dimensional real normed space `E` with `f ω ∈ S` a.e.,
    the expectation `∫ ω, f ω ∂μ` lies in `convexHull ℝ S`. -/
theorem integral_mem_convexHull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set E} {f : Ω → E}
    (hf_int : Integrable f μ) (hfS : ∀ᵐ ω ∂μ, f ω ∈ S) :
    (∫ ω, f ω ∂μ) ∈ convexHull ℝ S := by
  let x₀ : E := ∫ ω, f ω ∂μ
  let g : Ω → E := fun ω => f ω - x₀
  let S' : Set E := (fun y => y - x₀) '' S
  have hg_int : Integrable g μ := hf_int.sub (integrable_const x₀)
  have hgS' : ∀ᵐ ω ∂μ, g ω ∈ S' := by
    filter_upwards [hfS] with ω hω
    exact ⟨f ω, hω, rfl⟩
  have hg0 : ∫ ω, g ω ∂μ = 0 := by
    change ∫ ω, (f ω - x₀) ∂μ = 0
    rw [integral_sub hf_int (integrable_const x₀), integral_const, probReal_univ, one_smul, sub_self]
  have h0 : (0 : E) ∈ convexHull ℝ S' :=
    zero_mem_convexHull_of_integral_eq_zero_aux (Module.finrank ℝ (⊤ : Submodule ℝ E)) ⊤ le_rfl
      (fun _ _ => trivial) hg_int hgS' hg0
  have hadd : (AffineMap.id ℝ E + AffineMap.const ℝ E x₀) '' S' = S := by
    ext y
    simp only [Set.mem_image, S', FunLike.coe_add, Pi.add_apply, AffineMap.id_apply, AffineMap.const_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hy; exact ⟨y - x₀, ⟨y, hy, rfl⟩, sub_add_cancel y x₀⟩
  have hmem : (0 : E) + x₀ ∈ (AffineMap.id ℝ E + AffineMap.const ℝ E x₀) '' convexHull ℝ S' :=
    ⟨0, h0, by simp⟩
  rw [AffineMap.image_convexHull, hadd, zero_add] at hmem
  exact hmem

/-- **Carathéodory Reduction for Arbitrary Probability Spaces**: For any probability space `(Ω, μ)`
    and any integrable `f : Ω → E` (`dim E = d`), there exist `m ≤ d + 1` points `ω : Fin m → Ω`
    and positive weights `w : Fin m → ℝ` summing to `1` such that
    `∑ i, w i • f (ω i) = ∫ x, f x ∂μ`. -/
theorem caratheodory_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → E} (hf_int : Integrable f μ) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ E + 1) (ω : Fin m → Ω) (w : Fin m → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • f (ω i) = ∫ x, f x ∂μ) := by
  have hmem : (∫ x, f x ∂μ) ∈ convexHull ℝ (Set.range f) :=
    integral_mem_convexHull hf_int (Filter.Eventually.of_forall fun x => ⟨x, rfl⟩)
  obtain ⟨ι, hfin, z, w, hz_range, hind, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    (AffineIndependent.card_le_finrank_succ hind).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hpick : ∀ i : Fin (Fintype.card ι), ∃ ω : Ω, f ω = z (e i) := fun i =>
    hz_range ⟨e i, rfl⟩
  choose ω hω using hpick
  refine ⟨Fintype.card ι, hcard, ω, fun i => w (e i),
    fun i => hw_pos (e i), ?_, ?_⟩
  · rw [Equiv.sum_comp e w]; exact hw_sum
  · simp_rw [hω]
    rw [Equiv.sum_comp e (fun j => w j • z j)]
    exact hcomb

/-- **Carathéodory Reduction for Countable Discrete Laws**: For any countable type `Z`,
    nonnegative weights `r : Z → ℝ` with `HasSum r 1`, and bounded `φ : Z → E`, there exist
    `m ≤ dim E + 1` positive-weight points `z : Fin m → Z` (`0 < r (z i)`) and positive weights
    `w : Fin m → ℝ` summing to `1` such that `∑ i, w i • φ (z i) = ∑' z, r z • φ z`. -/
theorem caratheodory_tsum {Z : Type*} [Countable Z] {r : Z → ℝ}
    (hr_nn : ∀ z, 0 ≤ r z) (hr_sum : HasSum r 1)
    {φ : Z → E} {B : ℝ} (hφ_bd : ∀ z, ‖φ z‖ ≤ B) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ E + 1) (z : Fin m → Z) (w : Fin m → ℝ),
      (∀ i, 0 < r (z i)) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i • φ (z i) = ∑' x, r x • φ x) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  let μ : Measure Z := Measure.sum (fun z : Z => ENNReal.ofReal (r z) • Measure.dirac z)
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hr_nn hr_sum.summable, hr_sum.tsum_eq, ENNReal.ofReal_one]
  have _ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable B
      (Filter.Eventually.of_forall hφ_bd)
  have hint_eq : ∫ x, φ x ∂μ = ∑' x, r x • φ x := by
    rw [integral_sum_measure hφ_int]
    congr 1; ext x
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hr_nn x)]
  let S : Set E := φ '' {z : Z | 0 < r z}
  have hφS : ∀ᵐ x ∂μ, φ x ∈ S := by
    rw [ae_iff]
    rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top : MeasurableSet _)]
    rw [tsum_eq_zero_iff]
    intro x
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hrx : 0 < r x
    · have hx : x ∉ {y : Z | ¬ φ y ∈ S} := by
        simp only [Set.mem_ofPred_eq, not_not]
        exact ⟨x, hrx, rfl⟩
      rw [Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top : MeasurableSet _),
        Set.indicator_of_notMem hx, mul_zero]
    · have hrx0 : r x = 0 := le_antisymm (not_lt.mp hrx) (hr_nn x)
      simp [hrx0]
  have hmem : (∫ x, φ x ∂μ) ∈ convexHull ℝ S := integral_mem_convexHull hφ_int hφS
  obtain ⟨ι, hfin, v, w, hv_range, hind, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    (AffineIndependent.card_le_finrank_succ hind).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hpick : ∀ i : Fin (Fintype.card ι), ∃ z : Z, 0 < r z ∧ φ z = v (e i) := fun i =>
    hv_range ⟨e i, rfl⟩
  choose z hz_pos hz_eq using hpick
  refine ⟨Fintype.card ι, hcard, z, fun i => w (e i), hz_pos,
    fun i => hw_pos (e i), ?_, ?_⟩
  · rw [Equiv.sum_comp e w]; exact hw_sum
  · simp_rw [hz_eq]
    rw [Equiv.sum_comp e (fun j => w j • v j), hcomb, hint_eq]

end Barycenter

/-! ### Part 2: General Public-Coin SI/NI `ε`-LDP Protocols (Arbitrary `U`, Countable `Z`) -/

/-- A general public-coin sequentially interactive `ε`-LDP protocol on `Fin k × Fin k` with `n`
    users, an arbitrary public-randomness probability space `(U, pubLaw)`, and a countable
    discrete message alphabet `Z`. -/
structure GeneralPublicCoinSIProtocol (k n : ℕ) (ε : ℝ) (U Z : Type)
    [MeasurableSpace U] [Countable Z] where
  pubLaw : Measure U
  isProb : IsProbabilityMeasure pubLaw
  channel : (t : Fin n) → U → (Fin t.1 → Z) → (Fin k × Fin k) → Z → ℝ
  nonneg : ∀ (t : Fin n) (u : U) (h : Fin t.1 → Z) (x : Fin k × Fin k) (z : Z),
    0 ≤ channel t u h x z
  hasSum_one : ∀ (t : Fin n) (u : U) (h : Fin t.1 → Z) (x : Fin k × Fin k),
    HasSum (channel t u h x) 1
  isLDP : ∀ (t : Fin n) (u : U) (h : Fin t.1 → Z) (x x' : Fin k × Fin k) (z : Z),
    channel t u h x z ≤ Real.exp ε * channel t u h x' z
  decide : U → (Fin n → Z) → Bool
  measurable_condReject : ∀ x : Fin n → Fin k × Fin k,
    Measurable fun u : U =>
      ∑' z : Fin n → Z,
        if decide u z = true then
          ∏ t : Fin n, channel t u (fun i => z ⟨i.1, lt_trans i.2 t.2⟩) (x t) (z t)
        else 0

/-- A general protocol is non-interactive (NI) if every user's channel depends only on `U`. -/
def GeneralPublicCoinSIProtocol.IsNonInteractive {k n : ℕ} {ε : ℝ} {U Z : Type}
    [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z) : Prop :=
  ∀ (t : Fin n) (u : U) (h₁ h₂ : Fin t.1 → Z), proto.channel t u h₁ = proto.channel t u h₂

/-- A deterministic-seed (fixed-`u`) `n`-step countable-output SI `ε`-LDP protocol tree. -/
structure DetCountableSIProtocol (k n : ℕ) (ε : ℝ) (Z : Type) [Countable Z] where
  channel : (t : Fin n) → (Fin t.1 → Z) → (Fin k × Fin k) → Z → ℝ
  nonneg : ∀ (t : Fin n) (h : Fin t.1 → Z) (x : Fin k × Fin k) (z : Z), 0 ≤ channel t h x z
  hasSum_one : ∀ (t : Fin n) (h : Fin t.1 → Z) (x : Fin k × Fin k), HasSum (channel t h x) 1
  isLDP : ∀ (t : Fin n) (h : Fin t.1 → Z) (x x' : Fin k × Fin k) (z : Z),
    channel t h x z ≤ Real.exp ε * channel t h x' z
  decide : (Fin n → Z) → Bool

/-- A deterministic-seed (fixed-`u`) `n`-step finite-output SI `ε`-LDP protocol tree. -/
structure DetFiniteSIProtocol (k n : ℕ) (ε : ℝ) (Z : Type) [Fintype Z] where
  channel : (t : Fin n) → (Fin t.1 → Z) → DMC (Fin k × Fin k) Z
  isLDP : ∀ (t : Fin n) (h : Fin t.1 → Z), IsEpsLDP ε (channel t h)
  decide : (Fin n → Z) → Bool

/-- Transcript probability given an input string `x : Fin n → Fin k × Fin k` for a deterministic
    countable-output protocol. -/
def detTranscriptProb {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (z : Fin n → Z) : ℝ :=
  ∏ t : Fin n, dp.channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩) (x t) (z t)

/-- Conditional probability of outputting `b : Bool` given input string `x` for a deterministic
    countable-output protocol. -/
noncomputable def detCondOutputProb {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (b : Bool) : ℝ :=
  ∑' z : Fin n → Z, if dp.decide z = b then detTranscriptProb dp x z else 0

/-- Conditional probability of outputting `b : Bool` given input string `x` for a deterministic
    finite-output protocol. -/
def detFiniteCondOutputProb {k n : ℕ} {ε : ℝ} {Z : Type} [Fintype Z]
    (dp : DetFiniteSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (b : Bool) : ℝ :=
  ∑ z : Fin n → Z,
    if dp.decide z = b then
      ∏ t : Fin n, (dp.channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t)
    else 0

/-- Fix `u : U` in a `GeneralPublicCoinSIProtocol` to obtain a `DetCountableSIProtocol`. -/
def GeneralPublicCoinSIProtocol.fixU {k n : ℕ} {ε : ℝ} {U Z : Type}
    [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z) (u : U) : DetCountableSIProtocol k n ε Z where
  channel t h x z := proto.channel t u h x z
  nonneg t h x z := proto.nonneg t u h x z
  hasSum_one t h x := proto.hasSum_one t u h x
  isLDP t h x x' z := proto.isLDP t u h x x' z
  decide z := proto.decide u z

/-- Conditional rejection/acceptance probability under i.i.d. `P` given `U = u`. -/
noncomputable def genOutputProbGivenU {k n : ℕ} {ε : ℝ} {U Z : Type}
    [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z)
    (P : ProbDist (Fin k × Fin k)) (u : U) (b : Bool) : ℝ :=
  ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) * detCondOutputProb (proto.fixU u) x b

/-- Overall probability of outputting `b : Bool` under i.i.d. `P` for a general protocol. -/
noncomputable def genOutputProb {k n : ℕ} {ε : ℝ} {U Z : Type}
    [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z)
    (P : ProbDist (Fin k × Fin k)) (b : Bool) : ℝ :=
  ∫ u, genOutputProbGivenU proto P u b ∂proto.pubLaw

/-- A general protocol solves independence testing at distance `α` if Type I and Type II errors
    are at most `1/3`. -/
def GeneralSolvesIndependenceTesting {k n : ℕ} {ε : ℝ} {U Z : Type}
    [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z) (α : ℝ) : Prop :=
  (∀ a b : ProbDist (Fin k), (2 / 3 : ℝ) ≤ genOutputProb proto (a.prod b) false) ∧
  (∀ P : ProbDist (Fin k × Fin k), AlternativeK k α P → (2 / 3 : ℝ) ≤ genOutputProb proto P true)

/-- Achievability by a general (arbitrary `U`, countable `Z`) public-coin SI `ε`-LDP protocol. -/
def GeneralAchievableSI (k n : ℕ) (α ε : ℝ) : Prop :=
  ∃ (U Z : Type) (_ : MeasurableSpace U) (_ : Countable Z)
    (proto : GeneralPublicCoinSIProtocol k n ε U Z),
    GeneralSolvesIndependenceTesting proto α

/-- Achievability by a general (arbitrary `U`, countable `Z`) public-coin NI `ε`-LDP protocol. -/
def GeneralAchievableNI (k n : ℕ) (α ε : ℝ) : Prop :=
  ∃ (U Z : Type) (_ : MeasurableSpace U) (_ : Countable Z)
    (proto : GeneralPublicCoinSIProtocol k n ε U Z),
    proto.IsNonInteractive ∧ GeneralSolvesIndependenceTesting proto α

/-- General sequentially interactive sample complexity `n_SI^gen(k, α, ε)`. -/
noncomputable def nSI_general (k : ℕ) (α ε : ℝ) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ GeneralAchievableSI k n α ε }

/-- General non-interactive sample complexity `n_NI^gen(k, α, ε)`. -/
noncomputable def nNI_general (k : ℕ) (α ε : ℝ) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ GeneralAchievableNI k n α ε }

/-! ### Part 3: Recursive Properties of `detTranscriptProb` and `detCondOutputProb` -/

lemma detTranscriptProb_nonneg {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (z : Fin n → Z) :
    0 ≤ detTranscriptProb dp x z :=
  Finset.prod_nonneg fun t _ => dp.nonneg t _ _ _

/-- Restrict an `(n + 1)`-step protocol to its residual `n`-step subprotocol after user `0`
    outputs `z₀ : Z`. -/
def DetCountableSIProtocol.tail {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k (n + 1) ε Z) (z₀ : Z) : DetCountableSIProtocol k n ε Z where
  channel t h := dp.channel t.succ (Fin.cons z₀ h)
  nonneg t h x z := dp.nonneg t.succ (Fin.cons z₀ h) x z
  hasSum_one t h x := dp.hasSum_one t.succ (Fin.cons z₀ h) x
  isLDP t h x x' z := dp.isLDP t.succ (Fin.cons z₀ h) x x' z
  decide z := dp.decide (Fin.cons z₀ z)

lemma detTranscriptProb_cons {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k (n + 1) ε Z)
    (x₀ : Fin k × Fin k) (y : Fin n → Fin k × Fin k) (z₀ : Z) (z' : Fin n → Z) :
    detTranscriptProb dp (Fin.cons x₀ y) (Fin.cons z₀ z') =
      dp.channel 0 Fin.elim0 x₀ z₀ * detTranscriptProb (dp.tail z₀) y z' := by
  unfold detTranscriptProb
  rw [Fin.prod_univ_succ]
  congr 1
  · congr 1
    funext i
    exact Fin.elim0 i
  · refine Finset.prod_congr rfl fun t _ => ?_
    simp only [DetCountableSIProtocol.tail, Fin.cons_succ]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

lemma detTranscriptProb_hasSum_one {k : ℕ} {ε : ℝ} {Z : Type} [Countable Z] :
    ∀ {n : ℕ} (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k),
      HasSum (detTranscriptProb dp x) 1
  | 0, dp, x => by
      have heq : detTranscriptProb dp x = fun _ => 1 := funext fun _ => by
        simp [detTranscriptProb]
      rw [heq]
      convert hasSum_fintype (fun _ : Fin 0 → Z => (1 : ℝ))
      simp
  | n + 1, dp, x => by
      let e : Z × (Fin n → Z) ≃ (Fin (n + 1) → Z) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun z => (z 0, Fin.tail z)
          left_inv := fun ⟨z₀, z'⟩ => by ext <;> simp
          right_inv := fun z => by simp }
      rw [← e.hasSum_iff]
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [hx]
      have hfun : (detTranscriptProb dp (Fin.cons (x 0) (Fin.tail x)) ∘ ⇑e) =
          fun p => dp.channel 0 Fin.elim0 (x 0) p.1 * detTranscriptProb (dp.tail p.1) (Fin.tail x) p.2 := by
        ext ⟨z₀, z'⟩; exact detTranscriptProb_cons dp (x 0) (Fin.tail x) z₀ z'
      rw [hfun]
      have hinner (z₀ : Z) :
          HasSum (fun z' : Fin n → Z =>
            dp.channel 0 Fin.elim0 (x 0) z₀ * detTranscriptProb (dp.tail z₀) (Fin.tail x) z')
            (dp.channel 0 Fin.elim0 (x 0) z₀) := by
        simpa using (detTranscriptProb_hasSum_one (dp.tail z₀) (Fin.tail x)).mul_left
          (dp.channel 0 Fin.elim0 (x 0) z₀)
      have houter : HasSum (fun z₀ : Z => dp.channel 0 Fin.elim0 (x 0) z₀) 1 :=
        dp.hasSum_one 0 Fin.elim0 (x 0)
      have hnn : ∀ p : Z × (Fin n → Z),
          0 ≤ dp.channel 0 Fin.elim0 (x 0) p.1 * detTranscriptProb (dp.tail p.1) (Fin.tail x) p.2 :=
        fun p => mul_nonneg (dp.nonneg 0 Fin.elim0 (x 0) p.1)
          (detTranscriptProb_nonneg (dp.tail p.1) (Fin.tail x) p.2)
      have hs_prod : Summable (fun p : Z × (Fin n → Z) =>
          dp.channel 0 Fin.elim0 (x 0) p.1 * detTranscriptProb (dp.tail p.1) (Fin.tail x) p.2) := by
        rw [summable_prod_of_nonneg hnn]
        refine ⟨fun z₀ => (hinner z₀).summable, ?_⟩
        simpa only [(hinner _).tsum_eq] using houter.summable
      rw [hs_prod.hasSum_iff, hs_prod.tsum_prod' (fun z₀ => (hinner z₀).summable)]
      simp_rw [(hinner _).tsum_eq]
      exact houter.tsum_eq

lemma detCondOutputProb_summable {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (b : Bool) :
    Summable fun z : Fin n → Z => if dp.decide z = b then detTranscriptProb dp x z else 0 := by
  refine Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact detTranscriptProb_nonneg dp x z; exact le_rfl])
    (fun z => by split_ifs <;> [exact le_rfl; exact detTranscriptProb_nonneg dp x z])
    (detTranscriptProb_hasSum_one dp x).summable

lemma detCondOutputProb_nonneg {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (b : Bool) :
    0 ≤ detCondOutputProb dp x b :=
  tsum_nonneg fun z => by split_ifs <;> [exact detTranscriptProb_nonneg dp x z; exact le_rfl]

lemma detCondOutputProb_add_false_true {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) :
    detCondOutputProb dp x false + detCondOutputProb dp x true = 1 := by
  unfold detCondOutputProb
  rw [← (detCondOutputProb_summable dp x false).tsum_add (detCondOutputProb_summable dp x true)]
  have heq : (fun z : Fin n → Z =>
      (if dp.decide z = false then detTranscriptProb dp x z else 0) +
      (if dp.decide z = true then detTranscriptProb dp x z else 0)) = detTranscriptProb dp x := by
    ext z; cases dp.decide z <;> simp
  rw [heq, (detTranscriptProb_hasSum_one dp x).tsum_eq]

lemma detCondOutputProb_le_one {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k n ε Z) (x : Fin n → Fin k × Fin k) (b : Bool) :
    detCondOutputProb dp x b ≤ 1 := by
  have h := detCondOutputProb_add_false_true dp x
  cases b
  · linarith [detCondOutputProb_nonneg dp x true]
  · linarith [detCondOutputProb_nonneg dp x false]

lemma detCondOutputProb_cons {k n : ℕ} {ε : ℝ} {Z : Type} [Countable Z]
    (dp : DetCountableSIProtocol k (n + 1) ε Z)
    (x₀ : Fin k × Fin k) (y : Fin n → Fin k × Fin k) (b : Bool) :
    detCondOutputProb dp (Fin.cons x₀ y) b =
      ∑' z₀ : Z, dp.channel 0 Fin.elim0 x₀ z₀ * detCondOutputProb (dp.tail z₀) y b := by
  unfold detCondOutputProb
  let e : Z × (Fin n → Z) ≃ (Fin (n + 1) → Z) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := fun ⟨z₀, z'⟩ => by ext <;> simp
      right_inv := fun z => by simp }
  rw [← e.tsum_eq]
  have hfun (p : Z × (Fin n → Z)) :
      (if dp.decide (e p) = b then detTranscriptProb dp (Fin.cons x₀ y) (e p) else 0) =
      dp.channel 0 Fin.elim0 x₀ p.1 *
        (if (dp.tail p.1).decide p.2 = b then detTranscriptProb (dp.tail p.1) y p.2 else 0) := by
    rcases p with ⟨z₀, z'⟩
    have hdec : dp.decide (e (z₀, z')) = (dp.tail z₀).decide z' := rfl
    rw [hdec]
    by_cases h : (dp.tail z₀).decide z' = b
    · simp only [h, ↓reduceIte, e, Equiv.coe_fn_mk]
      exact detTranscriptProb_cons dp x₀ y z₀ z'
    · simp [h]
  simp_rw [hfun]
  have hnn (p : Z × (Fin n → Z)) :
      0 ≤ dp.channel 0 Fin.elim0 x₀ p.1 *
        (if (dp.tail p.1).decide p.2 = b then detTranscriptProb (dp.tail p.1) y p.2 else 0) :=
    mul_nonneg (dp.nonneg 0 Fin.elim0 x₀ p.1)
      (by split_ifs <;> [exact detTranscriptProb_nonneg (dp.tail p.1) y p.2; exact le_rfl])
  have hs : Summable fun p : Z × (Fin n → Z) =>
      dp.channel 0 Fin.elim0 x₀ p.1 *
        (if (dp.tail p.1).decide p.2 = b then detTranscriptProb (dp.tail p.1) y p.2 else 0) := by
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun z₀ => (detCondOutputProb_summable (dp.tail z₀) y b).mul_left (dp.channel 0 Fin.elim0 x₀ z₀), ?_⟩
    refine Summable.of_nonneg_of_le (fun z₀ => tsum_nonneg fun z' => hnn (z₀, z')) (fun z₀ => ?_)
      (dp.hasSum_one 0 Fin.elim0 x₀).summable
    have hle1 : detCondOutputProb (dp.tail z₀) y b ≤ 1 := detCondOutputProb_le_one (dp.tail z₀) y b
    have hmul : (∑' z' : Fin n → Z, dp.channel 0 Fin.elim0 x₀ z₀ *
        (if (dp.tail z₀).decide z' = b then detTranscriptProb (dp.tail z₀) y z' else 0)) =
        dp.channel 0 Fin.elim0 x₀ z₀ * detCondOutputProb (dp.tail z₀) y b := by
      unfold detCondOutputProb; exact tsum_mul_left
    rw [hmul]
    calc dp.channel 0 Fin.elim0 x₀ z₀ * detCondOutputProb (dp.tail z₀) y b
        ≤ dp.channel 0 Fin.elim0 x₀ z₀ * 1 :=
          mul_le_mul_of_nonneg_left hle1 (dp.nonneg 0 Fin.elim0 x₀ z₀)
      _ = dp.channel 0 Fin.elim0 x₀ z₀ := mul_one _
  rw [hs.tsum_prod' (fun z₀ => (detCondOutputProb_summable (dp.tail z₀) y b).mul_left (dp.channel 0 Fin.elim0 x₀ z₀))]
  congr 1; ext z₀
  dsimp only
  exact tsum_mul_left

/-! ### Part 4: Remark 1 — Finite-Alphabet Compression Theorem -/

/-- Exact compressed message alphabet size bound from Remark 1:
    `M(k, 0) = 1`, `M(k, n) = k^2 * (1 + k^(2*(n-1))) + 1` for `n ≥ 1`. -/
def compressedZCard (k n : ℕ) : ℕ :=
  if n = 0 then 1 else k ^ 2 * (1 + k ^ (2 * (n - 1))) + 1

lemma compressedZCard_pos (k n : ℕ) : 0 < compressedZCard k n := by
  unfold compressedZCard; split_ifs <;> omega

lemma compressedZCard_mono (k n : ℕ) (hk : 0 < k) :
    compressedZCard k n ≤ compressedZCard k (n + 1) := by
  cases n with
  | zero =>
      simp only [compressedZCard, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, mul_zero, pow_zero]
      omega
  | succ m =>
      simp only [compressedZCard, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hpow : k ^ (2 * m) ≤ k ^ (2 * (m + 1)) :=
        Nat.pow_le_pow_right hk (by omega)
      nlinarith

/-- Embed a `DetFiniteSIProtocol` on `Fin m₁` into `Fin m₂` (when `0 < m₁ ≤ m₂`), preserving
    `detFiniteCondOutputProb` on every input string `x`. -/
def DetFiniteSIProtocol.embed {k n m₁ m₂ : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂)
    (dp : DetFiniteSIProtocol k n ε (Fin m₁)) : DetFiniteSIProtocol k n ε (Fin m₂) where
  channel t h :=
    if hh : ∀ i : Fin t.1, (h i).1 < m₁ then
      { trans := fun x j =>
          if hj : j.1 < m₁ then
            (dp.channel t (fun i => ⟨(h i).1, hh i⟩)).trans x ⟨j.1, hj⟩
          else 0
        nonneg := fun x j => by
          split_ifs with hj
          · exact (dp.channel t _).nonneg x ⟨j.1, hj⟩
          · exact le_rfl
        sum_one := fun x => by
          let f : Fin m₂ → ℝ := fun j =>
            if hj : j.1 < m₁ then (dp.channel t (fun i => ⟨(h i).1, hh i⟩)).trans x ⟨j.1, hj⟩ else 0
          change ∑ j : Fin m₂, f j = 1
          have hfilt : ∑ j : Fin m₂, f j = ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => j.1 < m₁), f j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m₂ => j.1 < m₁)]
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => ¬ j.1 < m₁), f j = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hnot := (Finset.mem_filter.mp hj).2
                simp [f, hnot]
            linarith
          rw [hfilt]
          have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ => j.1 < m₁), f j =
              ∑ j : Fin m₁, (dp.channel t (fun i => ⟨(h i).1, hh i⟩)).trans x j := by
            refine Finset.sum_nbij (fun j : Fin m₂ => if hj : j.1 < m₁ then ⟨j.1, hj⟩ else ⟨0, hm₁⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
              exact Fin.ext hab
            · intro j _
              refine ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, ?_, ?_⟩
              · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              · simp [j.2]
            · intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              simp [f, hj']
          rw [hbij]
          exact (dp.channel t _).sum_one x }
    else
      { trans := fun _ j => if j = ⟨0, lt_of_lt_of_le hm₁ hle⟩ then 1 else 0
        nonneg := fun _ j => by split_ifs <;> norm_num
        sum_one := fun _ => by simp }
  isLDP t h := by
    intro x x' j
    by_cases hh : ∀ i : Fin t.1, (h i).1 < m₁
    · rw [dite_cond_eq_true (eq_true hh)]
      dsimp only
      by_cases hj : j.1 < m₁
      · rw [dite_cond_eq_true (eq_true hj), dite_cond_eq_true (eq_true hj)]
        exact dp.isLDP t (fun i => ⟨(h i).1, hh i⟩) x x' ⟨j.1, hj⟩
      · rw [dite_cond_eq_false (eq_false hj), dite_cond_eq_false (eq_false hj), mul_zero]
    · rw [dite_cond_eq_false (eq_false hh)]
      dsimp only
      have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
      split_ifs <;> linarith
  decide z :=
    if hz : ∀ t : Fin n, (z t).1 < m₁ then
      dp.decide (fun t => ⟨(z t).1, hz t⟩)
    else false

lemma DetFiniteSIProtocol.embed_condOutputProb {k n m₁ m₂ : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂)
    (dp : DetFiniteSIProtocol k n ε (Fin m₁)) (x : Fin n → Fin k × Fin k) (b : Bool) :
    detFiniteCondOutputProb (dp.embed hε hm₁ hle) x b = detFiniteCondOutputProb dp x b := by
  unfold detFiniteCondOutputProb
  have hzero : ∀ z ∈ Finset.univ.filter (fun z : Fin n → Fin m₂ => ¬ ∀ t : Fin n, (z t).1 < m₁),
      (if (dp.embed hε hm₁ hle).decide z = b then
        ∏ t : Fin n, ((dp.embed hε hm₁ hle).channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t)
      else 0) = 0 := by
    intro z hz
    have hnot : ¬ ∀ t : Fin n, (z t).1 < m₁ := (Finset.mem_filter.mp hz).2
    push Not at hnot
    let S : Finset (Fin n) := Finset.univ.filter (fun t => ¬ (z t).1 < m₁)
    have hSne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hnot
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_lt.mpr ht⟩⟩
    let t₀ := S.min' hSne
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hSne
    have ht₀_ge : ¬ (z t₀).1 < m₁ := (Finset.mem_filter.mp ht₀_mem).2
    have hprev : ∀ i : Fin t₀.1, (z ⟨i.1, lt_trans i.2 t₀.2⟩).1 < m₁ := by
      intro i
      by_contra hbad
      have hmem : (⟨i.1, lt_trans i.2 t₀.2⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
      have hle' : t₀ ≤ ⟨i.1, lt_trans i.2 t₀.2⟩ := Finset.min'_le S _ hmem
      have : t₀.1 ≤ i.1 := hle'
      omega
    have hfac0 : ((dp.embed hε hm₁ hle).channel t₀ (fun i => z ⟨i.1, lt_trans i.2 t₀.2⟩)).trans (x t₀) (z t₀) = 0 := by
      simp [DetFiniteSIProtocol.embed, hprev, ht₀_ge]
    have hprod0 : ∏ t : Fin n, ((dp.embed hε hm₁ hle).channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) hfac0
    simp [hprod0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n → Fin m₂ => ∀ t : Fin n, (z t).1 < m₁)]
  rw [Finset.sum_eq_zero hzero, add_zero]
  refine Finset.sum_nbij (fun z : Fin n → Fin m₂ => fun t : Fin n =>
      if ht : (z t).1 < m₁ then ⟨(z t).1, ht⟩ else ⟨0, hm₁⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
    funext t
    have ht := congrFun heq t
    simp only [h1 t, h2 t, ↓reduceDIte, Fin.mk.injEq] at ht
    exact Fin.ext ht
  · intro z _
    refine ⟨fun t => ⟨(z t).1, lt_of_lt_of_le (z t).2 hle⟩, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => (z t).2⟩)
    · funext t; simp [(z t).2]
  · intro z hz
    have hgood : ∀ t : Fin n, (z t).1 < m₁ := (Finset.mem_filter.mp hz).2
    have hdec : (dp.embed hε hm₁ hle).decide z = dp.decide (fun t => ⟨(z t).1, hgood t⟩) := by
      simp [DetFiniteSIProtocol.embed, hgood]
    have harg : (fun t : Fin n => if ht : (z t).1 < m₁ then (⟨(z t).1, ht⟩ : Fin m₁) else ⟨0, hm₁⟩) =
        fun t => ⟨(z t).1, hgood t⟩ := funext fun t => by simp only [hgood t, ↓reduceDIte]
    rw [hdec, harg]
    by_cases hb : dp.decide (fun t => ⟨(z t).1, hgood t⟩) = b
    · simp only [hb, ↓reduceIte]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hh : ∀ i : Fin t.1, (z ⟨i.1, lt_trans i.2 t.2⟩).1 < m₁ := fun i => hgood _
      simp [DetFiniteSIProtocol.embed, hh, hgood t]
    · simp [hb]

/-- **Step 1 of Remark 1 (Compressing Countable Output Alphabet `Z` at Fixed `u`)**:
    Any `n`-step deterministic countable-output SI `ε`-LDP protocol compresses to a finite-output
    protocol on `Fin (compressedZCard k n)` with identical conditional output probabilities on
    every input tuple `x : Fin n → Fin k × Fin k`. -/
theorem compress_countable_outputs {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    {Z : Type} [Countable Z] :
    ∀ {n : ℕ} (dp : DetCountableSIProtocol k n ε Z),
      ∃ dp' : DetFiniteSIProtocol k n ε (Fin (compressedZCard k n)),
        ∀ (x : Fin n → Fin k × Fin k) (b : Bool),
          detFiniteCondOutputProb dp' x b = detCondOutputProb dp x b
  | 0, dp => by
      refine ⟨{
        channel := fun t => Fin.elim0 t
        isLDP := fun t => Fin.elim0 t
        decide := fun _ => dp.decide Fin.elim0 }, ?_⟩
      intro x b
      unfold detFiniteCondOutputProb detCondOutputProb
      have hfin : (∑ _z : Fin 0 → Fin (compressedZCard k 0),
          if dp.decide Fin.elim0 = b then (1 : ℝ) else 0) =
          if dp.decide Fin.elim0 = b then 1 else 0 := by
        simp
      have hcnt : (∑' z : Fin 0 → Z, if dp.decide z = b then detTranscriptProb dp x z else 0) =
          if dp.decide Fin.elim0 = b then 1 else 0 := by
        have heq : (fun z : Fin 0 → Z => if dp.decide z = b then detTranscriptProb dp x z else 0) =
            fun _ => if dp.decide Fin.elim0 = b then 1 else 0 := by
          ext z
          have hz : z = Fin.elim0 := funext fun i => Fin.elim0 i
          simp [hz, detTranscriptProb]
        rw [heq, tsum_fintype]
        simp
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact hfin.trans hcnt.symm
  | n + 1, dp => by
      have hIH : ∀ z₀ : Z, ∃ dpsub : DetFiniteSIProtocol k n ε (Fin (compressedZCard k n)),
          ∀ (y : Fin n → Fin k × Fin k) (b : Bool),
            detFiniteCondOutputProb dpsub y b = detCondOutputProb (dp.tail z₀) y b :=
        fun z₀ => compress_countable_outputs hk hε (dp.tail z₀)
      choose sub' hsub' using hIH
      let Q₀ : (Fin k × Fin k) → Z → ℝ := dp.channel 0 Fin.elim0
      let K2 : ℝ := ((k : ℝ) ^ 2)
      have hK2_pos : 0 < K2 := by dsimp [K2]; positivity
      let r : Z → ℝ := fun z => K2⁻¹ * ∑ x : Fin k × Fin k, Q₀ x z
      have hr_nn : ∀ z, 0 ≤ r z := fun z =>
        mul_nonneg (inv_nonneg.mpr hK2_pos.le) (Finset.sum_nonneg fun x _ => dp.nonneg 0 Fin.elim0 x z)
      have hr_sum : HasSum r 1 := by
        have hsum_x : HasSum (fun z => ∑ x : Fin k × Fin k, Q₀ x z) (∑ _ : Fin k × Fin k, (1 : ℝ)) :=
          hasSum_sum fun x _ => dp.hasSum_one 0 Fin.elim0 x
        have hcard : (∑ _ : Fin k × Fin k, (1 : ℝ)) = K2 := by
          simp [K2, sq]
        rw [hcard] at hsum_x
        simpa [r, inv_mul_cancel₀ hK2_pos.ne'] using hsum_x.mul_left K2⁻¹
      let E_idx := (Fin k × Fin k) ⊕ ((Fin k × Fin k) × (Fin n → Fin k × Fin k))
      let v : Z → (Fin k × Fin k) → ℝ := fun z x => if 0 < r z then Q₀ x z / r z else 0
      let c : Z → (Fin n → Fin k × Fin k) → ℝ := fun z y => detCondOutputProb (dp.tail z) y true
      let φ : Z → (E_idx → ℝ) := fun z idx =>
        match idx with
        | Sum.inl x => v z x
        | Sum.inr (x, y) => v z x * c z y
      have hv_le : ∀ z x, 0 ≤ v z x ∧ v z x ≤ K2 := by
        intro z x
        dsimp only [v]
        split_ifs with hrz
        · constructor
          · exact div_nonneg (dp.nonneg 0 Fin.elim0 x z) hrz.le
          · rw [div_le_iff₀ hrz]
            have hle : Q₀ x z ≤ ∑ x' : Fin k × Fin k, Q₀ x' z :=
              Finset.single_le_sum (fun x' _ => dp.nonneg 0 Fin.elim0 x' z) (Finset.mem_univ x)
            have hr_eq : K2 * r z = ∑ x' : Fin k × Fin k, Q₀ x' z := by
              dsimp only [r]; rw [mul_inv_cancel_left₀ hK2_pos.ne']
            linarith
        · exact ⟨le_rfl, hK2_pos.le⟩
      have hφ_bd : ∀ z, ‖φ z‖ ≤ K2 := by
        intro z
        rw [pi_norm_le_iff_of_nonneg hK2_pos.le]
        intro idx
        cases idx with
        | inl x =>
            rw [Real.norm_of_nonneg (hv_le z x).1]
            exact (hv_le z x).2
        | inr xy =>
            rcases xy with ⟨x, y⟩
            have hc0 := detCondOutputProb_nonneg (dp.tail z) y true
            have hc1 := detCondOutputProb_le_one (dp.tail z) y true
            rw [Real.norm_of_nonneg (mul_nonneg (hv_le z x).1 hc0)]
            calc v z x * c z y ≤ v z x * 1 := mul_le_mul_of_nonneg_left hc1 (hv_le z x).1
              _ = v z x := mul_one _
              _ ≤ K2 := (hv_le z x).2
      obtain ⟨m, hm_le, z_ret, w_ret, hz_pos, hw_pos, hw_sum, hcomb⟩ :=
        caratheodory_tsum hr_nn hr_sum hφ_bd
      have hdim : Module.finrank ℝ (E_idx → ℝ) = k ^ 2 * (1 + k ^ (2 * n)) := by
        rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        ring
      have hm_le_M : m ≤ compressedZCard k (n + 1) := by
        have hM : compressedZCard k (n + 1) = k ^ 2 * (1 + k ^ (2 * n)) + 1 := by
          simp [compressedZCard]
        omega
      have hcoord (idx : E_idx) :
          ∑ j : Fin m, w_ret j * φ (z_ret j) idx = ∑' z : Z, r z * φ z idx := by
        have h1 := congrFun hcomb idx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]
        have hsum_φ : Summable (fun z : Z => r z • φ z) := by
          refine Summable.of_norm_bounded (hr_sum.summable.mul_right K2) fun z => ?_
          rw [norm_smul, Real.norm_of_nonneg (hr_nn z)]
          exact mul_le_mul_of_nonneg_left (hφ_bd z) (hr_nn z)
        have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E_idx => ℝ) idx).map_tsum hsum_φ
        simpa [smul_eq_mul] using h2
      have hrv (z : Z) (x : Fin k × Fin k) : r z * v z x = Q₀ x z := by
        dsimp only [v]
        split_ifs with hrz
        · exact mul_div_cancel₀ _ hrz.ne'
        · have hrz0 : r z = 0 := le_antisymm (not_lt.mp hrz) (hr_nn z)
          have hsum0 : ∑ x' : Fin k × Fin k, Q₀ x' z = 0 := by
            have h1 : K2 * r z = ∑ x' : Fin k × Fin k, Q₀ x' z := by
              dsimp only [r]; rw [mul_inv_cancel_left₀ hK2_pos.ne']
            rw [hrz0, mul_zero] at h1
            exact h1.symm
          have hQx0 : Q₀ x z = 0 := by
            have hle := Finset.single_le_sum (fun x' _ => dp.nonneg 0 Fin.elim0 x' z) (Finset.mem_univ x)
            exact le_antisymm (hle.trans hsum0.le) (dp.nonneg 0 Fin.elim0 x z)
          simp [hrz0, hQx0]
      let M := compressedZCard k (n + 1)
      have hM_pos : 0 < M := compressedZCard_pos k (n + 1)
      have hMn_pos : 0 < compressedZCard k n := compressedZCard_pos k n
      have hMn_le : compressedZCard k n ≤ M := compressedZCard_mono k n hk
      let embSub (j : Fin m) : DetFiniteSIProtocol k n ε (Fin M) :=
        (sub' (z_ret j)).embed hε hMn_pos hMn_le
      let dummyChan : DMC (Fin k × Fin k) (Fin M) :=
        { trans := fun _ j => if j = ⟨0, hM_pos⟩ then 1 else 0
          nonneg := fun _ j => by split_ifs <;> norm_num
          sum_one := fun _ => by simp }
      have hdummy_ldp : IsEpsLDP ε dummyChan := fun _ _ j => by
        dsimp [dummyChan]
        have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
        split_ifs <;> linarith
      have hm_pos : 0 < m := by
        by_contra hm0; push Not at hm0
        have hm_eq : m = 0 := Nat.eq_zero_of_le_zero hm0
        have : ∑ i : Fin m, w_ret i = 0 := by simp [hm_eq]
        linarith [hw_sum]
      let Q₀' : DMC (Fin k × Fin k) (Fin M) :=
        { trans := fun x j => if hj : j.1 < m then w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) x else 0
          nonneg := fun x j => by
            split_ifs with hj
            · exact mul_nonneg (hw_pos _).le (hv_le _ _).1
            · exact le_rfl
          sum_one := fun x => by
            have hfilt : (∑ j : Fin M, if hj : j.1 < m then w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) x else 0) =
                ∑ j : Fin m, w_ret j * v (z_ret j) x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.1 < m)]
              have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.1 < m),
                  (if hj : j.1 < m then w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) x else 0) = 0 :=
                Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
              rw [h0, add_zero]
              refine Finset.sum_nbij (fun j : Fin M => if hj : j.1 < m then ⟨j.1, hj⟩ else ⟨0, hm_pos⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a ha b hb hab
                have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
                exact Fin.ext hab
              · intro j _
                refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm_le_M⟩,
                  Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩), by simp [j.2]⟩
              · intro j hj
                have hj' := (Finset.mem_filter.mp hj).2
                simp [hj']
            rw [hfilt]
            have h1 := hcoord (Sum.inl x)
            simp only [φ] at h1
            rw [h1]
            simp_rw [hrv]
            exact (dp.hasSum_one 0 Fin.elim0 x).tsum_eq }
      have hQ₀'_ldp : IsEpsLDP ε Q₀' := fun x x' j => by
        dsimp only [Q₀']
        split_ifs with hj
        · have hrz := hz_pos ⟨j.1, hj⟩
          have hw := hw_pos ⟨j.1, hj⟩
          simp only [v, hrz, ↓reduceIte]
          have hldp := dp.isLDP 0 Fin.elim0 x x' (z_ret ⟨j.1, hj⟩)
          have hdiv : Q₀ x (z_ret ⟨j.1, hj⟩) / r (z_ret ⟨j.1, hj⟩) ≤
              Real.exp ε * (Q₀ x' (z_ret ⟨j.1, hj⟩) / r (z_ret ⟨j.1, hj⟩)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hldp hrz.le
          have := mul_le_mul_of_nonneg_left hdiv hw.le
          linarith
        · simp
      let dp' : DetFiniteSIProtocol k (n + 1) ε (Fin M) :=
        { channel := fun t h =>
            Fin.cases (fun _ => Q₀') (fun s h' =>
              if hj : (h' ⟨0, Nat.succ_pos s.1⟩).1 < m then
                (embSub ⟨(h' ⟨0, Nat.succ_pos s.1⟩).1, hj⟩).channel s
                  (fun i => h' ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
              else dummyChan) t h
          isLDP := fun t h => by
            cases t using Fin.cases with
            | zero => exact hQ₀'_ldp
            | succ s =>
                dsimp only [Fin.cases_succ]
                split_ifs with hj
                · exact (embSub ⟨(h ⟨0, Nat.succ_pos s.1⟩).1, hj⟩).isLDP s _
                · exact hdummy_ldp
          decide := fun z =>
            if hj : (z 0).1 < m then
              (embSub ⟨(z 0).1, hj⟩).decide (Fin.tail z)
            else false }
      refine ⟨dp', ?_⟩
      have htrue (x : Fin (n + 1) → Fin k × Fin k) :
          detFiniteCondOutputProb dp' x true = detCondOutputProb dp x true := by
        have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [hx, detCondOutputProb_cons]
        unfold detFiniteCondOutputProb
        let e : Fin M × (Fin n → Fin M) ≃ (Fin (n + 1) → Fin M) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun z => (z 0, Fin.tail z)
            left_inv := fun ⟨z₀, z'⟩ => by ext <;> simp
            right_inv := fun z => by simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hstep (j : Fin M) :
            (∑ z' : Fin n → Fin M,
              if dp'.decide (e (j, z')) = true then
                ∏ t : Fin (n + 1),
                  (dp'.channel t (fun i => (e (j, z')) ⟨i.1, lt_trans i.2 t.2⟩)).trans
                    ((Fin.cons (x 0) (Fin.tail x)) t) ((e (j, z')) t)
              else 0) =
            if hj : j.1 < m then
              w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0) * c (z_ret ⟨j.1, hj⟩) (Fin.tail x)
            else 0 := by
          split_ifs with hj
          · have hterm (z' : Fin n → Fin M) :
                (if dp'.decide (e (j, z')) = true then
                  ∏ t : Fin (n + 1),
                    (dp'.channel t (fun i => (e (j, z')) ⟨i.1, lt_trans i.2 t.2⟩)).trans
                      ((Fin.cons (x 0) (Fin.tail x)) t) ((e (j, z')) t)
                else 0) =
                (w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0)) *
                  (if (embSub ⟨j.1, hj⟩).decide z' = true then
                    ∏ s : Fin n,
                      ((embSub ⟨j.1, hj⟩).channel s (fun i => z' ⟨i.1, lt_trans i.2 s.2⟩)).trans
                        ((Fin.tail x) s) (z' s)
                  else 0) := by
              have hdec : dp'.decide (e (j, z')) = (embSub ⟨j.1, hj⟩).decide z' := by
                simp [dp', e, hj]
              rw [hdec]
              split_ifs with hd
              · rw [Fin.prod_univ_succ]
                simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
                congr 1
                · change Q₀'.trans (x 0) j = w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0)
                  simp [Q₀', hj]
                · refine Finset.prod_congr rfl fun s _ => ?_
                  simp only [dp', Fin.cases_succ]
                  have h0 : (Fin.cons j z' : Fin (n + 1) → Fin M) ⟨0, lt_trans (Nat.succ_pos s.1) s.succ.2⟩ = j := rfl
                  simp only [h0, hj, ↓reduceDIte]
                  rfl
              · ring
            simp_rw [hterm, ← Finset.mul_sum]
            change (w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0)) *
                detFiniteCondOutputProb (embSub ⟨j.1, hj⟩) (Fin.tail x) true = _
            rw [(sub' (z_ret ⟨j.1, hj⟩)).embed_condOutputProb hε hMn_pos hMn_le, hsub']
          · refine Finset.sum_eq_zero fun z' _ => ?_
            have hdec : dp'.decide (e (j, z')) = false := by simp [dp', e, hj]
            simp [hdec]
        simp_rw [hstep]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.1 < m)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.1 < m),
            (if hj : j.1 < m then w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0) * c (z_ret ⟨j.1, hj⟩) (Fin.tail x) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h0, add_zero]
        have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m),
            if hj : j.1 < m then w_ret ⟨j.1, hj⟩ * v (z_ret ⟨j.1, hj⟩) (x 0) * c (z_ret ⟨j.1, hj⟩) (Fin.tail x) else 0) =
            ∑ j : Fin m, w_ret j * (v (z_ret j) (x 0) * c (z_ret j) (Fin.tail x)) := by
          refine Finset.sum_nbij (fun j : Fin M => if hj : j.1 < m then ⟨j.1, hj⟩ else ⟨0, hm_pos⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
            exact Fin.ext hab
          · intro j _
            refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm_le_M⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩), by simp [j.2]⟩
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            simp [hj', mul_assoc]
        rw [hbij]
        have h1 := hcoord (Sum.inr (x 0, Fin.tail x))
        simp only [φ] at h1
        rw [h1]
        congr 1; ext z₀
        rw [← mul_assoc, hrv]
      have hfin_sum (x : Fin (n + 1) → Fin k × Fin k) :
          detFiniteCondOutputProb dp' x false + detFiniteCondOutputProb dp' x true = 1 := by
        unfold detFiniteCondOutputProb
        rw [← Finset.sum_add_distrib]
        have heq : (∑ z : Fin (n + 1) → Fin M,
            ((if dp'.decide z = false then ∏ t : Fin (n + 1), (dp'.channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t) else 0) +
             (if dp'.decide z = true then ∏ t : Fin (n + 1), (dp'.channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t) else 0))) =
            ∑ z : Fin (n + 1) → Fin M, ∏ t : Fin (n + 1),
              (dp'.channel t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t) := by
          refine Finset.sum_congr rfl fun z _ => by cases dp'.decide z <;> simp
        rw [heq]
        have hsum_prod : ∀ {r : ℕ} (ch : (t : Fin r) → (Fin t.1 → Fin M) → DMC (Fin k × Fin k) (Fin M))
            (y : Fin r → Fin k × Fin k),
            ∑ z : Fin r → Fin M, ∏ t : Fin r, (ch t (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (y t) (z t) = 1 := by
          intro r
          induction r with
          | zero => intro ch y; simp
          | succ r ih =>
              intro ch y
              rw [← Equiv.sum_comp (finSuccFunEquiv r (Fin M)).symm, Fintype.sum_prod_type]
              have hterm (f : Fin r → Fin M) (z_last : Fin M) :
                  (∏ t : Fin (r + 1),
                    (ch t (fun i => ((finSuccFunEquiv r (Fin M)).symm (f, z_last)) ⟨i.1, lt_trans i.2 t.2⟩)).trans
                      (y t) (((finSuccFunEquiv r (Fin M)).symm (f, z_last)) t)) =
                  (∏ t : Fin r,
                    (ch t.castSucc (fun i => f ⟨i.1, lt_trans i.2 t.2⟩)).trans (y t.castSucc) (f t)) *
                  (ch (Fin.last r) f).trans (y (Fin.last r)) z_last := by
                rw [Fin.prod_univ_castSucc]
                congr 1
                · refine Finset.prod_congr rfl fun t _ => ?_
                  simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, t.2, ↓reduceDIte]
                  congr 1; congr 1
                  funext i
                  have hi : i.1 < r := lt_trans i.2 t.2
                  simp [hi]
                · simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fin.val_last, lt_irrefl, ↓reduceDIte]
                  congr 1; congr 1
                  funext i
                  simp [i.2]
              simp_rw [hterm, ← Finset.mul_sum, (ch (Fin.last r) _).sum_one, mul_one]
              exact ih (fun t => ch t.castSucc) (fun t => y t.castSucc)
        exact hsum_prod dp'.channel x
      intro x b
      cases b
      · linarith [hfin_sum x, detCondOutputProb_add_false_true dp x, htrue x]
      · exact htrue x

/-- Helper: expand `prefixProb` as a sum over input strings `x : Fin r → Fin k × Fin k`. -/
private lemma prefixProb_eq_sum_inputs {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (u : U) :
    ∀ (r : ℕ) (hr : r ≤ n) (z : Fin r → Z),
      prefixProb proto P u r hr z =
        ∑ x : Fin r → Fin k × Fin k, (∏ t : Fin r, P.pmf (x t)) *
          ∏ t : Fin r, (proto.channel ⟨t.1, lt_of_lt_of_le t.2 hr⟩ u
            (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t)
  | 0, _, _ => by simp [prefixProb]
  | r + 1, hr, z => by
      simp only [prefixProb]
      rw [prefixProb_eq_sum_inputs proto P u r (Nat.le_of_succ_le hr) (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      simp only [stepOutputDist]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (finSuccFunEquiv r (Fin k × Fin k)).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x_prev _ => ?_
      refine Finset.sum_congr rfl fun x_last _ => ?_
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have h1 : (∏ t : Fin r, P.pmf (((finSuccFunEquiv r (Fin k × Fin k)).symm (x_prev, x_last)) t.castSucc)) =
          ∏ t : Fin r, P.pmf (x_prev t) :=
        Finset.prod_congr rfl fun t _ => by simp [finSuccFunEquiv, t.2]
      have h2 : P.pmf (((finSuccFunEquiv r (Fin k × Fin k)).symm (x_prev, x_last)) (Fin.last r)) =
          P.pmf x_last := by simp [finSuccFunEquiv]
      have h3 : (∏ t : Fin r,
          (proto.channel ⟨t.castSucc.1, lt_of_lt_of_le t.castSucc.2 hr⟩ u
            (fun i => z ⟨i.1, lt_trans i.2 t.castSucc.2⟩)).trans
            (((finSuccFunEquiv r (Fin k × Fin k)).symm (x_prev, x_last)) t.castSucc)
            (z t.castSucc)) =
          ∏ t : Fin r,
            (proto.channel ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hr)⟩ u
              (fun i => z ⟨i.1, Nat.lt_succ_of_lt (lt_trans i.2 t.2)⟩)).trans
              (x_prev t) (z ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        Finset.prod_congr rfl fun t _ => by
          simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, t.2, ↓reduceDIte]
          rfl
      have h4 : (proto.channel ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩ u
            (fun i => z ⟨i.1, lt_trans i.2 (Fin.last r).2⟩)).trans
          (((finSuccFunEquiv r (Fin k × Fin k)).symm (x_prev, x_last)) (Fin.last r))
          (z (Fin.last r)) =
          (proto.channel ⟨r, hr⟩ u (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).trans
            x_last (z ⟨r, Nat.lt_succ_self r⟩) := by
        simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fin.val_last, lt_irrefl, ↓reduceDIte]
        rfl
      rw [h1, h2, h3, h4]
      ring

/-- Relate `outputProb` of a finite `PublicCoinSIProtocol` to `detFiniteCondOutputProb`. -/
lemma outputProb_eq_sum_cond {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (P : ProbDist (Fin k × Fin k)) (b : Bool) :
    outputProb proto P b =
      ∑ u : U, proto.pubLaw.pmf u *
        ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) *
          detFiniteCondOutputProb ⟨fun t h => proto.channel t u h,
            fun t h => proto.isLDP t u h, fun z => proto.decide u z⟩ x b := by
  unfold outputProb transcriptDist prefixDist detFiniteCondOutputProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner : (∑ z : Fin n → Z,
      if proto.decide u z = b then proto.pubLaw.pmf u * prefixProb proto P u n le_rfl z else 0) =
      proto.pubLaw.pmf u * ∑ z : Fin n → Z,
        if proto.decide u z = b then prefixProb proto P u n le_rfl z else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [hinner]
  congr 1
  simp_rw [prefixProb_eq_sum_inputs proto P u n le_rfl]
  have hswap : (∑ z : Fin n → Z,
      if proto.decide u z = b then
        ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) *
          ∏ t : Fin n, (proto.channel t u (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t)
      else 0) =
      ∑ z : Fin n → Z, ∑ x : Fin n → Fin k × Fin k,
        (∏ t : Fin n, P.pmf (x t)) *
          (if proto.decide u z = b then
            ∏ t : Fin n, (proto.channel t u (fun i => z ⟨i.1, lt_trans i.2 t.2⟩)).trans (x t) (z t)
          else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]

/-- **Remark 1 (Finite-Alphabet Compression of Public-Coin SI Protocols)**:
    Any `n`-user general public-coin SI `ε`-LDP protocol over an arbitrary public-randomness
    probability space `(U, pubLaw)` and countable message alphabet `Z` compresses exactly—without
    changing `n`, `ε`, or any decision probability `ℙ_P(ψ = b)`—to a finite
    `PublicCoinSIProtocol k n ε (Fin mU) (Fin (compressedZCard k n))` with `mU ≤ k^(2n) + 1`. -/
theorem finite_alphabet_compression {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    {U Z : Type} [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z) :
    ∃ (mU : ℕ) (_ : mU ≤ k ^ (2 * n) + 1)
      (proto' : PublicCoinSIProtocol k n ε (Fin mU) (Fin (compressedZCard k n))),
      ∀ (P : ProbDist (Fin k × Fin k)) (b : Bool),
        outputProb proto' P b = genOutputProb proto P b := by
  have _ : IsProbabilityMeasure proto.pubLaw := proto.isProb
  have hstep1 : ∀ u : U, ∃ dpu : DetFiniteSIProtocol k n ε (Fin (compressedZCard k n)),
      ∀ (x : Fin n → Fin k × Fin k) (b : Bool),
        detFiniteCondOutputProb dpu x b = detCondOutputProb (proto.fixU u) x b :=
    fun u => compress_countable_outputs hk hε (proto.fixU u)
  choose dpu hdpu using hstep1
  let g : U → ((Fin n → Fin k × Fin k) → ℝ) :=
    fun u x => detCondOutputProb (proto.fixU u) x true
  have hg_meas : Measurable g :=
    Measurable.of_eval fun x => proto.measurable_condReject x
  have hg_bd : ∀ u, ‖g u‖ ≤ 1 := fun u => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [Real.norm_of_nonneg (detCondOutputProb_nonneg (proto.fixU u) x true)]
    exact detCondOutputProb_le_one (proto.fixU u) x true
  have hg_int : Integrable g proto.pubLaw :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bd)
  obtain ⟨mU, hmU_le, u_ret, lam, hlam_pos, hlam_sum, hcomb⟩ :=
    caratheodory_integral hg_int
  have hdimU : Module.finrank ℝ ((Fin n → Fin k × Fin k) → ℝ) = k ^ (2 * n) := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ← sq, ← pow_mul]
  have hmU_bd : mU ≤ k ^ (2 * n) + 1 := by omega
  let proto' : PublicCoinSIProtocol k n ε (Fin mU) (Fin (compressedZCard k n)) :=
    { pubLaw :=
        { pmf := lam
          nonneg := fun i => (hlam_pos i).le
          sum_one := hlam_sum }
      channel := fun t i h => (dpu (u_ret i)).channel t h
      isLDP := fun t i h => (dpu (u_ret i)).isLDP t h
      decide := fun i z => (dpu (u_ret i)).decide z }
  refine ⟨mU, hmU_bd, proto', ?_⟩
  have hg_coord (x : Fin n → Fin k × Fin k) :
      ∑ i : Fin mU, lam i * g (u_ret i) x = ∫ u, g u x ∂proto.pubLaw := by
    have h1 := congrFun hcomb x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n → Fin k × Fin k => ℝ) x).integral_comp_comm hg_int
    simpa using h2.symm
  -- Helper: finite sum of integrable functions and integral of finite sum
  have hfin_int : ∀ {ι : Type} (s : Finset ι) (F : ι → U → ℝ),
      (∀ i ∈ s, Integrable (F i) proto.pubLaw) →
      Integrable (fun u => ∑ i ∈ s, F i u) proto.pubLaw := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have h1 : (fun u => ∑ i ∈ insert a s, F i u) = fun u => F a u + ∑ i ∈ s, F i u := by
          ext u; exact Finset.sum_insert ha
        rw [h1]
        exact (hF a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hfin_integral : ∀ {ι : Type} (s : Finset ι) (F : ι → U → ℝ),
      (∀ i ∈ s, Integrable (F i) proto.pubLaw) →
      ∫ u, (∑ i ∈ s, F i u) ∂proto.pubLaw = ∑ i ∈ s, ∫ u, F i u ∂proto.pubLaw := by
    intro ι s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hadd := integral_add (μ := proto.pubLaw) (f := F a) (g := fun u => ∑ i ∈ s, F i u)
          (hF a (Finset.mem_insert_self a s))
          (hfin_int s F fun i hi => hF i (Finset.mem_insert_of_mem hi))
        rw [hadd, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
  have htrue (P : ProbDist (Fin k × Fin k)) :
      outputProb proto' P true = genOutputProb proto P true := by
    rw [outputProb_eq_sum_cond]
    simp only [proto', hdpu]
    calc ∑ i : Fin mU, lam i * ∑ x : Fin n → Fin k × Fin k,
            (∏ t : Fin n, P.pmf (x t)) * g (u_ret i) x
        = ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) *
            ∑ i : Fin mU, lam i * g (u_ret i) x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) * ∫ u, g u x ∂proto.pubLaw := by
          simp_rw [hg_coord]
      _ = ∫ u, ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) * g u x ∂proto.pubLaw := by
          have hint_x (x : Fin n → Fin k × Fin k) :
              Integrable (fun u => (∏ t : Fin n, P.pmf (x t)) * g u x) proto.pubLaw := by
            have hgx : Integrable (fun u => g u x) proto.pubLaw :=
              Integrable.of_bound (proto.measurable_condReject x).aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun u => by
                  rw [Real.norm_of_nonneg (detCondOutputProb_nonneg (proto.fixU u) x true)]
                  exact detCondOutputProb_le_one (proto.fixU u) x true)
            exact hgx.const_mul _
          rw [hfin_integral Finset.univ (fun x u => (∏ t : Fin n, P.pmf (x t)) * g u x) (fun x _ => hint_x x)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_const_mul]
      _ = genOutputProb proto P true := rfl
  have hsum_fin (P : ProbDist (Fin k × Fin k)) :
      outputProb proto' P false + outputProb proto' P true = 1 := by
    unfold outputProb
    rw [← Finset.sum_add_distrib]
    calc ∑ uz : Fin mU × (Fin n → Fin (compressedZCard k n)),
          ((if proto'.decide uz.1 uz.2 = false then (transcriptDist proto' P).pmf uz else 0) +
           (if proto'.decide uz.1 uz.2 = true then (transcriptDist proto' P).pmf uz else 0))
        = ∑ uz, (transcriptDist proto' P).pmf uz :=
          Finset.sum_congr rfl fun uz _ => by cases proto'.decide uz.1 uz.2 <;> simp
      _ = 1 := (transcriptDist proto' P).sum_one
  have hsum_gen (P : ProbDist (Fin k × Fin k)) :
      genOutputProb proto P false + genOutputProb proto P true = 1 := by
    have hP_prod_sum : ∑ x : Fin n → Fin k × Fin k, ∏ t : Fin n, P.pmf (x t) = 1 := by
      have := (Fintype.prod_sum (fun (_ : Fin n) (x : Fin k × Fin k) => P.pmf x)).symm
      simp_rw [P.sum_one, Finset.prod_const_one] at this
      exact this
    have hgiven (u : U) :
        genOutputProbGivenU proto P u false + genOutputProbGivenU proto P u true = 1 := by
      unfold genOutputProbGivenU
      rw [← Finset.sum_add_distrib]
      calc ∑ x : Fin n → Fin k × Fin k,
            ((∏ t, P.pmf (x t)) * detCondOutputProb (proto.fixU u) x false +
             (∏ t, P.pmf (x t)) * detCondOutputProb (proto.fixU u) x true)
          = ∑ x : Fin n → Fin k × Fin k,
              (∏ t, P.pmf (x t)) * (detCondOutputProb (proto.fixU u) x false +
                detCondOutputProb (proto.fixU u) x true) :=
            Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin n → Fin k × Fin k, ∏ t, P.pmf (x t) := by
            simp_rw [detCondOutputProb_add_false_true, mul_one]
        _ = 1 := hP_prod_sum
    have hint_true : Integrable (fun u => genOutputProbGivenU proto P u true) proto.pubLaw := by
      unfold genOutputProbGivenU
      refine hfin_int Finset.univ (fun x u => (∏ t : Fin n, P.pmf (x t)) * g u x) fun x _ => ?_
      have hgx : Integrable (fun u => g u x) proto.pubLaw :=
        Integrable.of_bound (proto.measurable_condReject x).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (detCondOutputProb_nonneg (proto.fixU u) x true)]
            exact detCondOutputProb_le_one (proto.fixU u) x true)
      exact hgx.const_mul _
    have hfalse_eq : (fun u => genOutputProbGivenU proto P u false) =
        fun u => 1 - genOutputProbGivenU proto P u true := by
      ext u; linarith [hgiven u]
    have hint_false : Integrable (fun u => genOutputProbGivenU proto P u false) proto.pubLaw := by
      rw [hfalse_eq]; exact (integrable_const 1).sub hint_true
    unfold genOutputProb
    rw [← integral_add hint_false hint_true]
    simp_rw [hgiven]
    rw [integral_const, probReal_univ, one_smul]
  intro P b
  cases b
  · linarith [hsum_fin P, hsum_gen P, htrue P]
  · exact htrue P

/-! ### Part 5: Embedding Finite Protocols and Equivalence of Sample Complexities -/

/-- Embed any finite `PublicCoinSIProtocol` as a `GeneralPublicCoinSIProtocol` (with discrete
    σ-algebra on `U`). -/
noncomputable def PublicCoinSIProtocol.toGeneral {k n : ℕ} {ε : ℝ} {U Z : Type}
    [Fintype U] [Fintype Z] (proto : PublicCoinSIProtocol k n ε U Z) :
    @GeneralPublicCoinSIProtocol k n ε U Z ⊤ (Finite.to_countable) := by
  let _ : MeasurableSpace U := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
  let μ : Measure U := Measure.sum (fun u : U => ENNReal.ofReal (proto.pubLaw.pmf u) • Measure.dirac u)
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => proto.pubLaw.nonneg u),
      proto.pubLaw.sum_one, ENNReal.ofReal_one]
  exact
    { pubLaw := μ
      isProb := ⟨hμ_univ⟩
      channel := fun t u h x z => (proto.channel t u h).trans x z
      nonneg := fun t u h x z => (proto.channel t u h).nonneg x z
      hasSum_one := fun t u h x => by
        simpa [(proto.channel t u h).sum_one x] using hasSum_fintype (fun z : Z => (proto.channel t u h).trans x z)
      isLDP := fun t u h x x' z => proto.isLDP t u h x x' z
      decide := proto.decide
      measurable_condReject := fun _ _ _ => trivial }

lemma PublicCoinSIProtocol.toGeneral_outputProb {k n : ℕ} {ε : ℝ} {U Z : Type}
    [Fintype U] [Fintype Z] (proto : PublicCoinSIProtocol k n ε U Z)
    (P : ProbDist (Fin k × Fin k)) (b : Bool) :
    @genOutputProb k n ε U Z ⊤ Finite.to_countable proto.toGeneral P b = outputProb proto P b := by
  let _ : MeasurableSpace U := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ => trivial⟩
  have _ : IsProbabilityMeasure proto.toGeneral.pubLaw := proto.toGeneral.isProb
  rw [outputProb_eq_sum_cond]
  unfold genOutputProb
  have hint_g : Integrable (fun u => genOutputProbGivenU proto.toGeneral P u b) proto.toGeneral.pubLaw := by
    refine Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ genOutputProbGivenU proto.toGeneral P y b :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun t _ => P.nonneg _)
        (detCondOutputProb_nonneg _ x b)
    have hle1 : genOutputProbGivenU proto.toGeneral P y b ≤ 1 := by
      calc genOutputProbGivenU proto.toGeneral P y b
          ≤ ∑ x : Fin n → Fin k × Fin k, (∏ t : Fin n, P.pmf (x t)) * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (detCondOutputProb_le_one _ x b) (Finset.prod_nonneg fun t _ => P.nonneg _)
        _ = ∑ x : Fin n → Fin k × Fin k, ∏ t : Fin n, P.pmf (x t) := by simp
        _ = 1 := by
            have := (Fintype.prod_sum (fun (_ : Fin n) (x : Fin k × Fin k) => P.pmf x)).symm
            simp_rw [P.sum_one, Finset.prod_const_one] at this; exact this
    rw [Real.norm_of_nonneg hnn]; exact hle1
  have hint_sum :
      ∫ u, genOutputProbGivenU proto.toGeneral P u b ∂proto.toGeneral.pubLaw =
      ∑' u : U, ∫ y, genOutputProbGivenU proto.toGeneral P y b ∂
        (ENNReal.ofReal (proto.pubLaw.pmf u) • Measure.dirac u) :=
    integral_sum_measure hint_g
  rw [hint_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (proto.pubLaw.nonneg u), smul_eq_mul]
  congr 1
  unfold genOutputProbGivenU detCondOutputProb detFiniteCondOutputProb
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [tsum_fintype]
  rfl

lemma PublicCoinSIProtocol.toGeneral_isNonInteractive {k n : ℕ} {ε : ℝ} {U Z : Type}
    [Fintype U] [Fintype Z] (proto : PublicCoinSIProtocol k n ε U Z)
    (hni : proto.IsNonInteractive) :
    @GeneralPublicCoinSIProtocol.IsNonInteractive k n ε U Z ⊤ Finite.to_countable proto.toGeneral := by
  intro t u h₁ h₂
  funext x z
  have := hni t u h₁ h₂
  simp [PublicCoinSIProtocol.toGeneral, this]

/-- Equivalence of SI achievability for general vs. finite-alphabet protocols (Remark 1). -/
theorem generalAchievableSI_iff_achievableSI {k n : ℕ} (hk : 0 < k) {α ε : ℝ} (hε : 0 ≤ ε) :
    GeneralAchievableSI k n α ε ↔ AchievableSI k n α ε := by
  constructor
  · rintro ⟨U, Z, hU, hZ, proto, hsol⟩
    obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression hk hε proto
    refine ⟨mU, compressedZCard k n, proto', ?_, ?_⟩
    · intro a b; rw [heq]; exact hsol.1 a b
    · intro P hP; rw [heq]; exact hsol.2 P hP
  · rintro ⟨mU, mZ, proto, hsol⟩
    refine ⟨Fin mU, Fin mZ, ⊤, Finite.to_countable, proto.toGeneral, ?_, ?_⟩
    · intro a b; rw [proto.toGeneral_outputProb]; exact hsol.1 a b
    · intro P hP; rw [proto.toGeneral_outputProb]; exact hsol.2 P hP

/-- General SI sample complexity equals finite-alphabet SI sample complexity. -/
theorem nSI_general_eq_nSI {k : ℕ} (hk : 0 < k) {α ε : ℝ} (hε : 0 ≤ ε) :
    nSI_general k α ε = nSI k α ε := by
  unfold nSI_general nSI
  congr 1
  ext n
  exact and_congr_right fun _ => generalAchievableSI_iff_achievableSI hk hε

lemma achievableNI_imp_generalAchievableNI {k n : ℕ} {α ε : ℝ}
    (h : AchievableNI k n α ε) : GeneralAchievableNI k n α ε := by
  obtain ⟨mU, mZ, proto, hni, hsol⟩ := h
  refine ⟨Fin mU, Fin mZ, ⊤, Finite.to_countable, proto.toGeneral,
    proto.toGeneral_isNonInteractive hni, ?_, ?_⟩
  · intro a b; rw [proto.toGeneral_outputProb]; exact hsol.1 a b
  · intro P hP; rw [proto.toGeneral_outputProb]; exact hsol.2 P hP

lemma nSI_general_le_nNI_general (k : ℕ) (α ε : ℝ)
    (h : ∃ n, 1 ≤ n ∧ GeneralAchievableNI k n α ε) :
    nSI_general k α ε ≤ nNI_general k α ε := by
  obtain ⟨n₀, hn₀⟩ := h
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨n₀, hn₀⟩
  rintro n ⟨hn, U, Z, hU, hZ, proto, _, hsol⟩
  exact ⟨hn, U, Z, hU, hZ, proto, hsol⟩

lemma nNI_general_le_nNI (k : ℕ) (α ε : ℝ)
    (h : ∃ n, 1 ≤ n ∧ AchievableNI k n α ε) :
    nNI_general k α ε ≤ nNI k α ε := by
  obtain ⟨n₀, hn₀⟩ := h
  apply csInf_le_csInf (OrderBot.bddBelow _) ⟨n₀, hn₀⟩
  rintro n ⟨hn, hni⟩
  exact ⟨hn, achievableNI_imp_generalAchievableNI hni⟩

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
