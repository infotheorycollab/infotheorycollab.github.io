import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Real Trace Pairing, PSD Helpers, and Frobenius Norm -/

/-- Real part of the Hilbert-Schmidt trace inner product `Re Tr(A * B)`. -/
def trReal {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (A * B).trace.re

/-- Squared Frobenius norm `‖A‖_F² = Re Tr(Aᴴ * A) = ∑ i j, ‖A i j‖²`. -/
def frobNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

lemma trReal_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    trReal A B = trReal B A := by
  unfold trReal
  rw [Matrix.trace_mul_comm]

lemma trReal_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    trReal (A + B) C = trReal A C + trReal B C := by
  simp [trReal, add_mul]

lemma trReal_add_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    trReal A (B + C) = trReal A B + trReal A C := by
  simp [trReal, mul_add]

lemma trReal_sub_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    trReal (A - B) C = trReal A C - trReal B C := by
  simp [trReal, sub_mul]

lemma trReal_sub_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    trReal A (B - C) = trReal A B - trReal A C := by
  simp [trReal, mul_sub]

lemma trReal_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    trReal ((c : ℂ) • A) B = c * trReal A B := by
  simp [trReal]

lemma trReal_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    trReal A ((c : ℂ) • B) = c * trReal A B := by
  simp [trReal]

lemma trReal_one_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    trReal A 1 = A.trace.re := by
  simp [trReal]

lemma trReal_one_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    trReal 1 A = A.trace.re := by
  simp [trReal]

lemma continuous_trReal_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℂ => trReal A B := by
  unfold trReal
  fun_prop

lemma continuous_trReal_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun B : Matrix (Fin d) (Fin d) ℂ => trReal A B := by
  unfold trReal
  fun_prop

lemma posSemidef_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma posSemidef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)
    rw [Complex.nonneg_iff]
    exact ⟨by simp [mul_nonneg hc h1.1], by simp [← h1.2]⟩

lemma frobNormSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_eq_trReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSq A = trReal Aᴴ A := by
  simp only [frobNormSq, trReal, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma frobNormSq_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    have h2 : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp [frobNormSq]

/-- Parallelogram identity for the squared Frobenius norm on convex combinations. -/
lemma frobNormSq_convex_comb {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    frobNormSq (((1 - θ : ℝ) : ℂ) • A + (θ : ℂ) • B) =
      (1 - θ) * frobNormSq A + θ * frobNormSq B - θ * (1 - θ) * frobNormSq (A - B) := by
  simp only [frobNormSq, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [hnorm, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### 2. Finite-Dimensional Concave-Convex Minimax Theorem (Sion's Theorem) -/

/-- **Sion Minimax Theorem in `EReal`** (compact convex `Y`, convex `X`,
`Ψ : E → F → ℝ` concave in `x ∈ X`, convex and continuous in `y ∈ Y`).
Proved via finite open subcovering of `Y` and `geometric_hahn_banach_point_closed` on `ℝ^k`. -/
theorem sion_minimax_ereal {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [FirstCountableTopology F] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (Ψ : E → F → ℝ)
    (hΨ_conc : ∀ y ∈ Y, ConcaveOn ℝ X (fun x => Ψ x y))
    (hΨ_conv : ∀ x ∈ X, ConvexOn ℝ Y (fun y => Ψ x y))
    (hΨ_cont : ∀ x ∈ X, ContinuousOn (fun y => Ψ x y) Y) :
    (⨅ y ∈ Y, ⨆ x ∈ X, (Ψ x y : EReal)) = (⨆ x ∈ X, ⨅ y ∈ Y, (Ψ x y : EReal)) := by
  classical
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨γ, hγ_lo, hγ_hi⟩ := EReal.exists_between_coe_real hlt
    have hcover : Y ⊆ ⋃ x ∈ X, {y : F | γ < Ψ x y} := by
      intro y hy
      have hy_gt : (γ : EReal) < ⨆ x ∈ X, (Ψ x y : EReal) :=
        lt_of_lt_of_le hγ_hi (iInf₂_le y hy)
      rw [lt_iSup_iff] at hy_gt
      obtain ⟨x, hx_gt⟩ := hy_gt
      rw [lt_iSup_iff] at hx_gt
      obtain ⟨hx, hval⟩ := hx_gt
      exact Set.mem_biUnion hx (EReal.coe_lt_coe_iff.mp hval)
    have hopen : ∀ x ∈ X, ∃ U : Set F, IsOpen U ∧ U ∩ Y = {y ∈ Y | γ < Ψ x y} := by
      intro x hx
      have hpre := continuousOn_iff'.mp (hΨ_cont x hx) (Set.Ioi γ) isOpen_Ioi
      obtain ⟨U, hUopen, hUeq⟩ := hpre
      refine ⟨U, hUopen, ?_⟩
      ext y
      have : y ∈ U ∩ Y ↔ y ∈ (fun y => Ψ x y) ⁻¹' Set.Ioi γ ∩ Y := by rw [← hUeq]
      simpa [Set.mem_inter_iff, and_comm] using this
    choose U hUopen hUeq using hopen
    have hcoverU : Y ⊆ ⋃ x ∈ X, if hx : x ∈ X then U x hx else ∅ := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hcover hy)
      refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      simp only [hx, ↓reduceDIte]
      have : y ∈ U x hx ∩ Y := by rw [hUeq x hx]; exact ⟨hy, hxy⟩
      exact this.1
    obtain ⟨t, htX, ht_fin, ht_cov⟩ := hY_comp.elim_finite_subcover_image
      (fun x hx => by simp only [hx, ↓reduceDIte]; exact hUopen x hx) hcoverU
    let s : Finset E := ht_fin.toFinset
    have hsX : ∀ x ∈ s, x ∈ X := fun x hx => htX (ht_fin.mem_toFinset.mp hx)
    have hs_cov : Y ⊆ ⋃ x ∈ s, if hx : x ∈ X then U x hx else ∅ := by
      intro y hy
      obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
      exact Set.mem_iUnion₂.mpr ⟨x, ht_fin.mem_toFinset.mpr hxt, hxy⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hY_ne
      obtain ⟨x₀, hx₀s, _⟩ := Set.mem_iUnion₂.mp (hs_cov hy₀)
      exact ⟨x₀, hx₀s⟩
    let k := s.card
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let x_fin : Fin k → E := fun i => (e i).1
    have hx_mem : ∀ i : Fin k, x_fin i ∈ X := fun i => hsX (e i).1 (e i).2
    have hfin_cov : ∀ y ∈ Y, ∃ i : Fin k, γ < Ψ (x_fin i) y := by
      intro y hy
      obtain ⟨x, hxs, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov hy)
      have hxX : x ∈ X := hsX x hxs
      simp only [hxX, ↓reduceDIte] at hxy
      have hy' : y ∈ U x hxX ∩ Y := ⟨hxy, hy⟩
      rw [hUeq x hxX] at hy'
      refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
      simpa [x_fin] using hy'.2
    let C : Set (EuclideanSpace ℝ (Fin k)) :=
      {v | ∃ y ∈ Y, ∀ i : Fin k, Ψ (x_fin i) y - γ ≤ v i}
    have hC_conv : Convex ℝ C := by
      rintro v₁ ⟨y₁, hy₁, hv₁⟩ v₂ ⟨y₂, hy₂, hv₂⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, hY_conv hy₁ hy₂ ha hb hab, fun i => ?_⟩
      have hci := (hΨ_conv (x_fin i) (hx_mem i)).2 hy₁ hy₂ ha hb hab
      dsimp only at hci
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci ⊢
      have h1 : a * (Ψ (x_fin i) y₁ - γ) ≤ a * v₁ i := mul_le_mul_of_nonneg_left (hv₁ i) ha
      have h2 : b * (Ψ (x_fin i) y₂ - γ) ≤ b * v₂ i := mul_le_mul_of_nonneg_left (hv₂ i) hb
      have h3 : a * (Ψ (x_fin i) y₁ - γ) + b * (Ψ (x_fin i) y₂ - γ) =
          a * Ψ (x_fin i) y₁ + b * Ψ (x_fin i) y₂ - γ := by
        calc a * (Ψ (x_fin i) y₁ - γ) + b * (Ψ (x_fin i) y₂ - γ)
            = a * Ψ (x_fin i) y₁ + b * Ψ (x_fin i) y₂ - (a + b) * γ := by ring
          _ = a * Ψ (x_fin i) y₁ + b * Ψ (x_fin i) y₂ - γ := by rw [hab, one_mul]
      linarith
    have hC_closed : IsClosed C := by
      rw [← isSeqClosed_iff_isClosed]
      intro u v hu hv
      choose y hy huv using hu
      obtain ⟨y₀, hy₀, φ, hφ_mono, hφ_tend⟩ := hY_comp.isSeqCompact hy
      refine ⟨y₀, hy₀, fun i => ?_⟩
      have hΨ_tend : Filter.Tendsto (fun n => Ψ (x_fin i) (y (φ n)) - γ) Filter.atTop
          (nhds (Ψ (x_fin i) y₀ - γ)) := by
        have hc := (hΨ_cont (x_fin i) (hx_mem i)).continuousWithinAt hy₀
        have ht : Filter.Tendsto (y ∘ φ) Filter.atTop (nhdsWithin y₀ Y) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
            (Filter.Eventually.of_forall fun n => hy (φ n))
        exact (hc.tendsto.comp ht).sub tendsto_const_nhds
      have hv_tend : Filter.Tendsto (fun n => u (φ n) i) Filter.atTop (nhds (v i)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).continuousAt.tendsto.comp hv).comp
          hφ_mono.tendsto_atTop
      exact le_of_tendsto_of_tendsto hΨ_tend hv_tend (Filter.Eventually.of_forall fun n => huv (φ n) i)
    have h0_not_mem : (0 : EuclideanSpace ℝ (Fin k)) ∉ C := by
      rintro ⟨y, hy, hle⟩
      obtain ⟨i, hi⟩ := hfin_cov y hy
      have := hle i
      simp only [PiLp.zero_apply] at this
      linarith
    obtain ⟨f, u, hf0, hfC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed h0_not_mem
    let w : Fin k → ℝ := fun i => f (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
    have hf_eq : ∀ v : EuclideanSpace ℝ (Fin k), f v = ∑ i : Fin k, w i * v i := by
      intro v
      have hv_sum : v = ∑ i : Fin k, v i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
        ext j
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hu_pos : 0 < u := by
      have : f 0 = 0 := map_zero f
      linarith
    have hw_nonneg : ∀ i : Fin k, 0 ≤ w i := by
      intro i
      by_contra hneg
      push Not at hneg
      obtain ⟨y₀, hy₀⟩ := hY_ne
      let v₀ : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun j => Ψ (x_fin j) y₀ - γ)
      let t_val : ℝ := max 0 ((u - f v₀) / w i) + 1
      have ht_pos : 0 < t_val := by positivity
      have hvtC : v₀ + t_val • WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈ C := by
        refine ⟨y₀, hy₀, fun j => ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply,
          v₀, WithLp.ofLp_toLp]
        by_cases hji : j = i
        · subst hji; simp; linarith
        · simp [hji]
      have hgt := hfC _ hvtC
      rw [map_add, map_smul, smul_eq_mul] at hgt
      have h1 : (u - f v₀) / w i < t_val := by
        have := le_max_right (0 : ℝ) ((u - f v₀) / w i)
        linarith
      have h2 : t_val * w i < u - f v₀ := by
        have := mul_lt_mul_of_neg_right h1 hneg
        rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
      linarith
    have hw_sum_pos : 0 < ∑ i : Fin k, w i := by
      have hnonneg : 0 ≤ ∑ i : Fin k, w i := Finset.sum_nonneg fun i _ => hw_nonneg i
      rcases eq_or_lt_of_le hnonneg with hzero | hpos
      · exfalso
        have hw0 : ∀ i : Fin k, w i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw_nonneg j)).mp hzero.symm i (Finset.mem_univ i)
        obtain ⟨y₀, hy₀⟩ := hY_ne
        let v₀ : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (fun j => Ψ (x_fin j) y₀ - γ)
        have hgt := hfC v₀ ⟨y₀, hy₀, fun j => le_rfl⟩
        rw [hf_eq] at hgt
        simp [hw0] at hgt
        linarith
      · exact hpos
    let S := ∑ i : Fin k, w i
    let p : Fin k → ℝ := fun i => w i / S
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw_nonneg i) hw_sum_pos.le
    have hp_sum : ∑ i : Fin k, p i = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self (ne_of_gt hw_sum_pos)
    let xbar : E := ∑ i : Fin k, p i • x_fin i
    have hxbar_mem : xbar ∈ X :=
      hX_conv.sum_mem (fun i _ => hp_nonneg i) hp_sum (fun i _ => hx_mem i)
    have hlow : ∀ y ∈ Y, γ + u / S ≤ Ψ xbar y := by
      intro y hy
      have hconc := (hΨ_conc y hy).le_map_sum (t := Finset.univ)
        (fun i _ => hp_nonneg i) hp_sum (fun i _ => hx_mem i)
      let vy : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun j => Ψ (x_fin j) y - γ)
      have hvy_gt : u < f vy := hfC vy ⟨y, hy, fun j => le_rfl⟩
      rw [hf_eq] at hvy_gt
      have hsum_eq : ∑ i : Fin k, p i * Ψ (x_fin i) y - γ =
          (∑ i : Fin k, w i * vy i) / S := by
        have h1 : ∑ i : Fin k, p i * Ψ (x_fin i) y - γ =
            ∑ i : Fin k, p i * (Ψ (x_fin i) y - γ) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        rw [h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [p, vy, WithLp.ofLp_toLp]
        ring
      have hdiv : u / S < (∑ i : Fin k, w i * vy i) / S :=
        div_lt_div_of_pos_right hvy_gt hw_sum_pos
      have hconc' : ∑ i : Fin k, p i * Ψ (x_fin i) y ≤ Ψ xbar y := by
        simpa [xbar, smul_eq_mul] using hconc
      linarith
    have hinf_ge : ((γ + u / S : ℝ) : EReal) ≤ ⨅ y ∈ Y, (Ψ xbar y : EReal) :=
      le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hlow y hy)
    have hsup_ge : ((γ + u / S : ℝ) : EReal) ≤ ⨆ x ∈ X, ⨅ y ∈ Y, (Ψ x y : EReal) :=
      le_trans hinf_ge (le_iSup₂ (f := fun x (_ : x ∈ X) => ⨅ y ∈ Y, (Ψ x y : EReal)) xbar hxbar_mem)
    have hγ_lt : (γ : EReal) < ((γ + u / S : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith [div_pos hu_pos hw_sum_pos])
    exact not_lt.mpr (le_trans hγ_lt.le hsup_ge) hγ_lo
  · refine iSup₂_le fun x hx => le_iInf₂ fun y hy => ?_
    exact le_trans (iInf₂_le y hy) (le_iSup₂ (f := fun x (_ : x ∈ X) => (Ψ x y : EReal)) x hx)

/-! ### 3. Spectral Functional Calculus (`matRpow`), Trace Nonnegativity, and Operator Inequalities -/

/-- Spectral power `A^t` for a Hermitian matrix `A`: applies `x ↦ if x ≤ 0 then 0 else x ^ t`
to each eigenvalue in an orthonormal eigenbasis. -/
def matRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => ((if h.eigenvalues i ≤ 0 then 0 else (h.eigenvalues i) ^ t : ℝ) : ℂ)) *
      (star h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  else 0

lemma matRpow_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (matRpow A t).IsHermitian := by
  classical
  unfold matRpow
  split_ifs with h
  · set U : Matrix (Fin d) (Fin d) ℂ := ↑h.eigenvectorUnitary
    set D : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun i => ((if h.eigenvalues i ≤ 0 then 0 else (h.eigenvalues i) ^ t : ℝ) : ℂ))
    have hD : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          Complex.star_def, Complex.conj_ofReal]
      · simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]
    change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD, Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

lemma matRpow_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (matRpow A t).PosSemidef := by
  classical
  unfold matRpow
  split_ifs with h
  · have hdiag : (Matrix.diagonal (fun i =>
        ((if h.eigenvalues i ≤ 0 then 0 else (h.eigenvalues i) ^ t : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      split_ifs with hi
      · simp
      · push Not at hi
        exact Complex.nonneg_iff.mpr ⟨by simpa using Real.rpow_nonneg hi.le t, rfl⟩
    exact hdiag.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  · exact Matrix.PosSemidef.zero

lemma matRpow_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    matRpow A 1 = A := by
  classical
  simp only [matRpow, hA.isHermitian, ↓reduceDIte]
  conv_rhs => rw [hA.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply, Function.comp_apply]
  split_ifs with hij hle
  · have h0 : hA.isHermitian.eigenvalues i = 0 := le_antisymm hle (hA.eigenvalues_nonneg i)
    simp [h0]
  · simp [Real.rpow_one]
  · rfl

lemma matRpow_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (s t : ℝ) :
    matRpow A s * matRpow A t = matRpow A (s + t) := by
  classical
  simp only [matRpow, hA, ↓reduceDIte]
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.eigenvectorUnitary
  set Ds : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((if hA.eigenvalues i ≤ 0 then 0 else (hA.eigenvalues i) ^ s : ℝ) : ℂ))
  set Dt : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((if hA.eigenvalues i ≤ 0 then 0 else (hA.eigenvalues i) ^ t : ℝ) : ℂ))
  set Dst : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((if hA.eigenvalues i ≤ 0 then 0 else (hA.eigenvalues i) ^ (s + t) : ℝ) : ℂ))
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hDsDt : Ds * Dt = Dst := by
    simp only [Ds, Dt, Dst, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    split_ifs with hle
    · simp
    · push Not at hle
      rw [← Complex.ofReal_mul, ← Real.rpow_add hle]
  calc (U * Ds * star U) * (U * Dt * star U)
      = U * (Ds * (star U * U) * Dt) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Ds * Dt) * star U := by rw [hUstarU, Matrix.mul_one]
    _ = U * Dst * star U := by rw [hDsDt]

lemma matRpow_zero_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matRpow A 0 = 1 := by
  classical
  simp only [matRpow, hA.isHermitian, ↓reduceDIte]
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hdiag : Matrix.diagonal (fun i =>
      ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1; ext i
    have hi : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
    simp [not_le.mpr hi]
  rw [hdiag, Matrix.mul_one]
  exact hUUstar

lemma matRpow_neg_one_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matRpow A (-1) * A = 1 := by
  calc matRpow A (-1) * A = matRpow A (-1) * matRpow A 1 := by rw [matRpow_one hA.posSemidef]
    _ = matRpow A (-1 + 1) := matRpow_add hA.isHermitian (-1) 1
    _ = matRpow A 0 := by rw [neg_add_cancel]
    _ = 1 := matRpow_zero_mul hA

lemma matRpow_mul_neg_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    A * matRpow A (-1) = 1 := by
  calc A * matRpow A (-1) = matRpow A 1 * matRpow A (-1) := by rw [matRpow_one hA.posSemidef]
    _ = matRpow A (1 + -1) := matRpow_add hA.isHermitian 1 (-1)
    _ = matRpow A 0 := by rw [add_neg_cancel]
    _ = 1 := matRpow_zero_mul hA

/-- Trace of the product of two PSD matrices is nonnegative. -/
lemma trReal_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trReal A B := by
  set S := matRpow A (1 / 2)
  have hS_herm : Sᴴ = S := matRpow_isHermitian A (1 / 2)
  have hA_eq : A = S * Sᴴ := by
    rw [hS_herm]
    calc A = matRpow A 1 := (matRpow_one hA).symm
      _ = matRpow A (1 / 2 + 1 / 2) := by norm_num
      _ = S * S := (matRpow_add hA.isHermitian (1 / 2) (1 / 2)).symm
  have h1 : (A * B).trace = (Sᴴ * B * S).trace := by
    rw [hA_eq, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (Sᴴ * B * S).PosSemidef := hB.conjTranspose_mul_mul_same S
  rw [trReal, h1]
  exact (Complex.nonneg_iff.mp h2.trace_nonneg).1

lemma trReal_mono_right {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hBC : B ≤ C) : trReal A B ≤ trReal A C := by
  have hdiff : 0 ≤ trReal A (C - B) := trReal_nonneg hA hBC
  rw [trReal_sub_right] at hdiff
  linarith

lemma trReal_mono_left {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hC : C.PosSemidef) (hAB : A ≤ B) : trReal A C ≤ trReal B C := by
  rw [trReal_comm A C, trReal_comm B C]
  exact trReal_mono_right hC hAB

/-- Operator norm bound for a Hermitian matrix via its eigenvalues: `A ≤ c • 1 ↔ ∀ i, λ_i ≤ c`. -/
lemma isHermitian_le_smul_one_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    A ≤ (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ↔ ∀ i, hA.eigenvalues i ≤ c := by
  rw [Matrix.le_iff]
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
      U * Matrix.diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs =>
      rw [hA.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply]
    calc (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - U * Matrix.diagonal _ * star U
        = U * ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * star U - U * Matrix.diagonal _ * star U := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUstar]
      _ = U * ((c : ℂ) • 1 - Matrix.diagonal _) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal _ * star U := by
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.diagonal_apply, smul_eq_mul, Function.comp_apply]
            split_ifs <;> simp [sub_eq_add_neg]
  rw [hspec]
  constructor
  · intro hpsd
    have hdiag : (Matrix.diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      have h1 := hpsd.conjTranspose_mul_mul_same U
      have h2 : Uᴴ * (U * Matrix.diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) * star U) * U =
          Matrix.diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) := by
        calc Uᴴ * (U * Matrix.diagonal _ * star U) * U
            = (star U * U) * Matrix.diagonal _ * (star U * U) := by simp only [Matrix.mul_assoc]; rfl
          _ = Matrix.diagonal _ := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      rwa [h2] at h1
    rw [Matrix.posSemidef_diagonal_iff] at hdiag
    intro i
    have hi := (Complex.nonneg_iff.mp (hdiag i)).1
    simp only [Complex.ofReal_re, sub_nonneg] at hi
    exact hi
  · intro hle
    have hdiag : (Matrix.diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr (hle i)], rfl⟩
    exact hdiag.mul_mul_conjTranspose_same U

/-- `A^t₂ ≤ M^(t₂ - t₁) • A^t₁` for `0 ≤ A ≤ M • 1` (`M > 0`) and `0 < t₁ ≤ t₂`. -/
lemma matRpow_le_smul_of_le_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {M t₁ t₂ : ℝ} (hM : 0 < M) (hAM : A ≤ (M : ℂ) • 1)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
    matRpow A t₂ ≤ ((M ^ (t₂ - t₁) : ℝ) : ℂ) • matRpow A t₁ := by
  classical
  have heig_le : ∀ i, hA.isHermitian.eigenvalues i ≤ M :=
    (isHermitian_le_smul_one_iff hA.isHermitian M).mp hAM
  rw [Matrix.le_iff]
  simp only [matRpow, hA.isHermitian, ↓reduceDIte]
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set D₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i =>
    ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₁ : ℝ) : ℂ))
  set D₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i =>
    ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₂ : ℝ) : ℂ))
  have hdiff : ((M ^ (t₂ - t₁) : ℝ) : ℂ) • (U * D₁ * star U) - U * D₂ * star U =
      U * Matrix.diagonal (fun i =>
        ((M ^ (t₂ - t₁) * (if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₁) -
          (if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₂) : ℝ) : ℂ)) *
      star U := by
    calc ((M ^ (t₂ - t₁) : ℝ) : ℂ) • (U * D₁ * star U) - U * D₂ * star U
        = (U * (((M ^ (t₂ - t₁) : ℝ) : ℂ) • D₁)) * star U - U * D₂ * star U := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * (((M ^ (t₂ - t₁) : ℝ) : ℂ) • D₁ - D₂) * star U := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal _ * star U := by
            congr 2; ext i j
            simp only [D₁, D₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> simp
  rw [hdiff]
  have hdiag : (Matrix.diagonal (fun i =>
      ((M ^ (t₂ - t₁) * (if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₁) -
        (if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t₂) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    refine Complex.nonneg_iff.mpr ⟨?_, rfl⟩
    simp only [Complex.ofReal_re, sub_nonneg]
    split_ifs with hle
    · simp
    · push Not at hle
      have h1 : (hA.isHermitian.eigenvalues i) ^ (t₂ - t₁) ≤ M ^ (t₂ - t₁) :=
        Real.rpow_le_rpow hle.le (heig_le i) (sub_nonneg.mpr ht)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hle.le t₁)
      rwa [← Real.rpow_add hle, sub_add_cancel] at h2
  exact hdiag.mul_mul_conjTranspose_same U

/-- Helper: `star (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = star u ⬝ᵥ ((Aᴴ * B) *ᵥ v)`. -/
lemma star_mulVec_dotProduct_mulVec {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = star u ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

lemma posSemidef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

lemma posDef_smul_one {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_one], fun x hx => ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := Complex.pos_iff.mp ((Matrix.PosDef.one (n := Fin d) (R := ℂ)).dotProduct_mulVec_pos hx)
  simp only [Matrix.one_mulVec] at h1
  exact Complex.pos_iff.mpr ⟨by simp [mul_pos hlam h1.1], by simp [← h1.2]⟩

/-- **Operator antimonotonicity of matrix inversion**: if `0 < A ≤ B` then `B⁻¹ ≤ A⁻¹`. -/
lemma matRpow_neg_one_anti {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matRpow B (-1) ≤ matRpow A (-1) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matRpow_isHermitian A (-1)).sub (matRpow_isHermitian B (-1)), fun u => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  suffices h : (star u ⬝ᵥ (matRpow B (-1) *ᵥ u)).re ≤ (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re by
    have hA_im : (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).im = 0 :=
      (Complex.nonneg_iff.mp ((matRpow_posSemidef A (-1)).dotProduct_mulVec_nonneg u)).2.symm
    have hB_im : (star u ⬝ᵥ (matRpow B (-1) *ᵥ u)).im = 0 :=
      (Complex.nonneg_iff.mp ((matRpow_posSemidef B (-1)).dotProduct_mulVec_nonneg u)).2.symm
    rw [Complex.nonneg_iff]
    exact ⟨by simp [h], by simp [hA_im, hB_im]⟩
  set w : Fin d → ℂ := matRpow B (-1) *ᵥ u
  have hwB : B *ᵥ w = u := by
    simp only [w, Matrix.mulVec_mulVec, matRpow_mul_neg_one hB, Matrix.one_mulVec]
  have hBval : star u ⬝ᵥ (matRpow B (-1) *ᵥ u) = star w ⬝ᵥ (B *ᵥ w) := by
    calc star u ⬝ᵥ w = star (B *ᵥ w) ⬝ᵥ w := by rw [hwB]
      _ = star w ⬝ᵥ (Bᴴ *ᵥ w) := by rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ (B *ᵥ w) := by rw [hB.isHermitian.eq]
  have hABw : (star w ⬝ᵥ (A *ᵥ w)).re ≤ (star w ⬝ᵥ (B *ᵥ w)).re := by
    have hdiff := (Complex.nonneg_iff.mp (hAB.dotProduct_mulVec_nonneg w)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
    linarith
  set x : Fin d → ℂ := matRpow A (-1/2) *ᵥ u
  set y : Fin d → ℂ := matRpow A (1/2) *ᵥ w
  have hxy : star x ⬝ᵥ y = star u ⬝ᵥ w := by
    have hhalf : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
    rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian A (-1/2)).eq,
      matRpow_add hA.isHermitian, hhalf, matRpow_zero_mul hA, Matrix.one_mulVec]
  have hxx : (star x ⬝ᵥ x).re = (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re := by
    have hhalf : (-1 / 2 : ℝ) + (-1 / 2) = -1 := by norm_num
    rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian A (-1/2)).eq,
      matRpow_add hA.isHermitian, hhalf]
  have hyy : (star y ⬝ᵥ y).re = (star w ⬝ᵥ (A *ᵥ w)).re := by
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian A (1/2)).eq,
      matRpow_add hA.isHermitian, hhalf, matRpow_one hA.posSemidef]
  have hcs : ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ i : Fin d, ‖x i‖ * ‖y i‖ := by
      calc ‖star x ⬝ᵥ y‖ = ‖∑ i : Fin d, star (x i) * y i‖ := rfl
        _ ≤ ∑ i : Fin d, ‖star (x i) * y i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖x i‖ * ‖y i‖ :=
            Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
    have hxx' : (star x ⬝ᵥ x).re = ∑ i : Fin d, ‖x i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hyy' : (star y ⬝ᵥ y).re = ∑ i : Fin d, ‖y i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hxx', hyy']
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hb_nonneg : 0 ≤ (star u ⬝ᵥ w).re :=
    (Complex.nonneg_iff.mp ((matRpow_posSemidef B (-1)).dotProduct_mulVec_nonneg u)).1
  have hsq : ((star u ⬝ᵥ w).re) ^ 2 ≤
      (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re * (star u ⬝ᵥ w).re := by
    calc ((star u ⬝ᵥ w).re) ^ 2
        ≤ ‖star x ⬝ᵥ y‖ ^ 2 := pow_le_pow_left₀ hb_nonneg (hxy ▸ Complex.re_le_norm _) 2
      _ ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := hcs
      _ = (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re * (star w ⬝ᵥ (A *ᵥ w)).re := by rw [hxx, hyy]
      _ ≤ (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re * (star w ⬝ᵥ (B *ᵥ w)).re :=
          mul_le_mul_of_nonneg_left hABw
            (Complex.nonneg_iff.mp ((matRpow_posSemidef A (-1)).dotProduct_mulVec_nonneg u)).1
      _ = (star u ⬝ᵥ (matRpow A (-1) *ᵥ u)).re * (star u ⬝ᵥ w).re := by rw [← hBval]
  rcases eq_or_lt_of_le hb_nonneg with h0 | hpos
  · rw [← h0]
    exact (Complex.nonneg_iff.mp ((matRpow_posSemidef A (-1)).dotProduct_mulVec_nonneg u)).1
  · nlinarith

/-- **Hansen-Pedersen operator Jensen inequality for matrix inversion**:
if `∑ V_jᴴ V_j = 1` and each `A_j > 0`, then `(∑ V_jᴴ A_j V_j)⁻¹ ≤ ∑ V_jᴴ A_j⁻¹ V_j`. -/
lemma hansen_pedersen_inv {d m : ℕ} (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hV : ∑ j : Fin m, (V j)ᴴ * V j = 1)
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ j, (A j).PosDef) :
    let S := ∑ j : Fin m, (V j)ᴴ * A j * V j
    S.PosDef ∧ matRpow S (-1) ≤ ∑ j : Fin m, (V j)ᴴ * matRpow (A j) (-1) * V j := by
  intro S
  have hS_psd : S.PosSemidef :=
    posSemidef_finset_sum Finset.univ _ fun j _ => (hA j).posSemidef.conjTranspose_mul_mul_same (V j)
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_psd.isHermitian, fun u hu => ?_⟩
    have hsum_norm : ∑ j : Fin m, (star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)).re = (star u ⬝ᵥ u).re := by
      have : ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u) = star u ⬝ᵥ u := by
        calc ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)
            = ∑ j : Fin m, star u ⬝ᵥ (((V j)ᴴ * V j) *ᵥ u) :=
                Finset.sum_congr rfl fun j _ => star_mulVec_dotProduct_mulVec (V j) (V j) u u
          _ = star u ⬝ᵥ ((∑ j : Fin m, (V j)ᴴ * V j) *ᵥ u) := by
                rw [Matrix.sum_mulVec, dotProduct_sum]
          _ = star u ⬝ᵥ u := by rw [hV, Matrix.one_mulVec]
      rw [← this, Complex.re_sum]
    have hnorm_pos : 0 < (star u ⬝ᵥ u).re := by
      have hpos := (Matrix.PosDef.one (n := Fin d) (R := ℂ)).re_dotProduct_pos hu
      simpa using hpos
    have hex : ∃ j : Fin m, V j *ᵥ u ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ j : Fin m, (star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)).re = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall j]
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have hterm_nonneg : ∀ j : Fin m, 0 ≤ star (V j *ᵥ u) ⬝ᵥ (A j *ᵥ (V j *ᵥ u)) :=
      fun j => (hA j).posSemidef.dotProduct_mulVec_nonneg _
    have hj₀_pos : 0 < star (V j₀ *ᵥ u) ⬝ᵥ (A j₀ *ᵥ (V j₀ *ᵥ u)) :=
      (hA j₀).dotProduct_mulVec_pos hj₀
    have h1 : star u ⬝ᵥ (S *ᵥ u) = ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (A j *ᵥ (V j *ᵥ u)) := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    exact Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₀, Finset.mem_univ _, hj₀_pos⟩
  refine ⟨hS_pd, ?_⟩
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  set R := ∑ j : Fin m, (V j)ᴴ * matRpow (A j) (-1) * V j
  have hR_psd : R.PosSemidef :=
    posSemidef_finset_sum Finset.univ _ fun j _ =>
      (matRpow_posSemidef (A j) (-1)).conjTranspose_mul_mul_same (V j)
  refine ⟨hR_psd.isHermitian.sub (matRpow_isHermitian S (-1)), fun u => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  suffices h : (star u ⬝ᵥ (matRpow S (-1) *ᵥ u)).re ≤ (star u ⬝ᵥ (R *ᵥ u)).re by
    have hR_im : (star u ⬝ᵥ (R *ᵥ u)).im = 0 :=
      (Complex.nonneg_iff.mp (hR_psd.dotProduct_mulVec_nonneg u)).2.symm
    have hS_im : (star u ⬝ᵥ (matRpow S (-1) *ᵥ u)).im = 0 :=
      (Complex.nonneg_iff.mp ((matRpow_posSemidef S (-1)).dotProduct_mulVec_nonneg u)).2.symm
    rw [Complex.nonneg_iff]
    exact ⟨by simp [h], by simp [hR_im, hS_im]⟩
  set w : Fin d → ℂ := matRpow S (-1) *ᵥ u
  have hwS : S *ᵥ w = u := by
    simp only [w, Matrix.mulVec_mulVec, matRpow_mul_neg_one hS_pd, Matrix.one_mulVec]
  let x : Fin m → Fin d → ℂ := fun j => matRpow (A j) (-1/2) *ᵥ (V j *ᵥ u)
  let y : Fin m → Fin d → ℂ := fun j => matRpow (A j) (1/2) *ᵥ (V j *ᵥ w)
  have hxy : ∑ j : Fin m, star (x j) ⬝ᵥ y j = star u ⬝ᵥ w := by
    have hhalf : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
    calc ∑ j : Fin m, star (x j) ⬝ᵥ y j
        = ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ w) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [x, y]
            rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian (A j) (-1/2)).eq,
              matRpow_add (hA j).isHermitian, hhalf, matRpow_zero_mul (hA j), Matrix.one_mulVec]
      _ = ∑ j : Fin m, star u ⬝ᵥ (((V j)ᴴ * V j) *ᵥ w) :=
            Finset.sum_congr rfl fun j _ => star_mulVec_dotProduct_mulVec (V j) (V j) u w
      _ = star u ⬝ᵥ ((∑ j : Fin m, (V j)ᴴ * V j) *ᵥ w) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = star u ⬝ᵥ w := by rw [hV, Matrix.one_mulVec]
  have hxx : ∑ j : Fin m, (star (x j) ⬝ᵥ x j).re = (star u ⬝ᵥ (R *ᵥ u)).re := by
    have hhalf : (-1 / 2 : ℝ) + (-1 / 2) = -1 := by norm_num
    have : ∑ j : Fin m, star (x j) ⬝ᵥ x j = star u ⬝ᵥ (R *ᵥ u) := by
      simp only [R, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [x]
      rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian (A j) (-1/2)).eq,
        matRpow_add (hA j).isHermitian, hhalf,
        star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← this, Complex.re_sum]
  have hyy : ∑ j : Fin m, (star (y j) ⬝ᵥ y j).re = (star u ⬝ᵥ w).re := by
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have : ∑ j : Fin m, star (y j) ⬝ᵥ y j = star u ⬝ᵥ w := by
      calc ∑ j : Fin m, star (y j) ⬝ᵥ y j
          = ∑ j : Fin m, star (V j *ᵥ w) ⬝ᵥ (A j *ᵥ (V j *ᵥ w)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [y]
              rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian (A j) (1/2)).eq,
                matRpow_add (hA j).isHermitian, hhalf, matRpow_one (hA j).posSemidef]
        _ = star w ⬝ᵥ (S *ᵥ w) := by
              simp only [S, Matrix.sum_mulVec, dotProduct_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star u ⬝ᵥ w := by
              have hSw : star (S *ᵥ w) ⬝ᵥ w = star w ⬝ᵥ (S *ᵥ w) := by
                rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hS_pd.isHermitian.eq]
              rw [← hSw, hwS]
    rw [← this, Complex.re_sum]
  have hcs : ‖star u ⬝ᵥ w‖ ^ 2 ≤ (star u ⬝ᵥ (R *ᵥ u)).re * (star u ⬝ᵥ w).re := by
    rw [← hxx, ← hyy, ← hxy]
    have h1 : ‖∑ j : Fin m, star (x j) ⬝ᵥ y j‖ ≤ ∑ p : Fin m × Fin d, ‖x p.1 p.2‖ * ‖y p.1 p.2‖ := by
      calc ‖∑ j : Fin m, star (x j) ⬝ᵥ y j‖
          = ‖∑ p : Fin m × Fin d, star (x p.1 p.2) * y p.1 p.2‖ := by
              rw [Fintype.sum_prod_type]; rfl
        _ ≤ ∑ p : Fin m × Fin d, ‖star (x p.1 p.2) * y p.1 p.2‖ := norm_sum_le _ _
        _ = ∑ p : Fin m × Fin d, ‖x p.1 p.2‖ * ‖y p.1 p.2‖ :=
            Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin m × Fin d => ‖x p.1 p.2‖) (fun p : Fin m × Fin d => ‖y p.1 p.2‖)
    have hxx' : ∑ j : Fin m, (star (x j) ⬝ᵥ x j).re = ∑ p : Fin m × Fin d, ‖x p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hyy' : ∑ j : Fin m, (star (y j) ⬝ᵥ y j).re = ∑ p : Fin m × Fin d, ‖y p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hxx', hyy']
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hs_nonneg : 0 ≤ (star u ⬝ᵥ w).re :=
    (Complex.nonneg_iff.mp ((matRpow_posSemidef S (-1)).dotProduct_mulVec_nonneg u)).1
  have hsq : ((star u ⬝ᵥ w).re) ^ 2 ≤ (star u ⬝ᵥ (R *ᵥ u)).re * (star u ⬝ᵥ w).re :=
    (pow_le_pow_left₀ hs_nonneg (Complex.re_le_norm _) 2).trans hcs
  rcases eq_or_lt_of_le hs_nonneg with h0 | hpos
  · rw [← h0]
    exact (Complex.nonneg_iff.mp (hR_psd.dotProduct_mulVec_nonneg u)).1
  · nlinarith

/-! ### 4. Integral Representation of `x^t` (`t ∈ (0, 1)`), Löwner-Heinz, and Hansen-Pedersen -/

lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrableOn_zero
  | insert a t ha ih =>
      have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    (∫ x in S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Normalization constant `C(t) = ∫_{0}^∞ s^(t-1) / (1 + s) ds ∈ (0, ∞)` for `t ∈ (0, 1)`. -/
def betaConst (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), s ^ (t - 1) / (1 + s)

lemma integrableOn_betaConst {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (fun s : ℝ => s ^ (t - 1) / (1 + s)) (Set.Ioi 0) := by
  have hmeas : Measurable (fun s : ℝ => s ^ (t - 1) / (1 + s)) :=
    (measurable_id.pow_const (t - 1)).div (measurable_const.add measurable_id)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun s : ℝ => s ^ (t - 1)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith))]
    exact div_le_self (Real.rpow_nonneg hs0.le _) (by linarith)
  · have hint : IntegrableOn (fun s : ℝ => s ^ (t - 2)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith))]
    have h1 : s ^ (t - 1) / (1 + s) ≤ s ^ (t - 1) / s :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)
    have h2 : s ^ (t - 1) / s = s ^ (t - 2) := by
      rw [← Real.rpow_sub_one hs0.ne']
      ring_nf
    linarith

lemma betaConst_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < betaConst t := by
  unfold betaConst
  have hint := integrableOn_betaConst ht0 ht1
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun s hs => lt_trans zero_lt_one hs.1
  have hle : ∫ s in Set.Ioc (1 : ℝ) 2, s ^ (t - 1) / (1 + s) ≤
      ∫ s in Set.Ioi (0 : ℝ), s ^ (t - 1) / (1 + s) := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall fun s hs => hsub hs)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    exact div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)
  have hlow : ∀ s ∈ Set.Ioc (1 : ℝ) 2, (2 : ℝ) ^ (t - 1) / 3 ≤ s ^ (t - 1) / (1 + s) := by
    intro s hs
    have hs1 : 1 < s := hs.1
    have hs2 : s ≤ 2 := hs.2
    have h1 : (2 : ℝ) ^ (t - 1) ≤ s ^ (t - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hs2 (by linarith)
    have h2 : s ^ (t - 1) / 3 ≤ s ^ (t - 1) / (1 + s) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by linarith) (by linarith)
    exact le_trans (div_le_div_of_nonneg_right h1 (by norm_num)) h2
  have hc_pos : 0 < (2 : ℝ) ^ (t - 1) / 3 := by positivity
  have hconst_le : ∫ _ in Set.Ioc (1 : ℝ) 2, ((2 : ℝ) ^ (t - 1) / 3) ≤
      ∫ s in Set.Ioc (1 : ℝ) 2, s ^ (t - 1) / (1 + s) := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hint.mono_set hsub) measurableSet_Ioc hlow
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1)] at hconst_le
  linarith

/-- Scalar integral identity: for `t ∈ (0, 1)` and `x ≥ 0`,
`∫_{0}^∞ (x / (x + λ)) * λ^(t-1) dλ = betaConst t * x^t`. -/
lemma rpow_integral_rep {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    (∫ lam in Set.Ioi (0 : ℝ), (x / (x + lam)) * lam ^ (t - 1)) =
      betaConst t * x ^ t := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow ht0.ne']
  · have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun lam : ℝ => (x / (x + lam)) * lam ^ (t - 1)) (0 : ℝ) hx_pos
    simp only [mul_zero] at hsub
    have hfun : ∀ s ∈ Set.Ioi (0 : ℝ),
        (x / (x + x * s)) * (x * s) ^ (t - 1) = x ^ (t - 1) * (s ^ (t - 1) / (1 + s)) := by
      intro s hs
      have hs0 : 0 < s := hs
      have h1s : (1 + s : ℝ) ≠ 0 := by linarith
      have hxs : x + x * s = x * (1 + s) := by ring
      rw [hxs, Real.mul_rpow hx_pos.le hs0.le]
      field_simp [hx_pos.ne', h1s]
    have heq : ∫ s in Set.Ioi (0 : ℝ), (x / (x + x * s)) * (x * s) ^ (t - 1) =
        x ^ (t - 1) * betaConst t := by
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
      rfl
    rw [heq] at hsub
    have hmul : x * (x ^ (t - 1) * betaConst t) = betaConst t * x ^ t := by
      have hxpow : x * x ^ (t - 1) = x ^ t := by
        calc x * x ^ (t - 1) = x ^ (1 : ℝ) * x ^ (t - 1) := by rw [Real.rpow_one]
          _ = x ^ (1 + (t - 1)) := (Real.rpow_add hx_pos 1 (t - 1)).symm
          _ = x ^ t := by ring_nf
      calc x * (x ^ (t - 1) * betaConst t) = (x * x ^ (t - 1)) * betaConst t := by ring
        _ = x ^ t * betaConst t := by rw [hxpow]
        _ = betaConst t * x ^ t := by ring
    have hinv : ∫ lam in Set.Ioi (0 : ℝ), (x / (x + lam)) * lam ^ (t - 1) =
        x * (x ^ (t - 1) * betaConst t) := by
      have := congrArg (x * ·) hsub
      simpa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne'] using this.symm
    rw [hinv, hmul]

lemma integrableOn_rpow_kernel {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 ≤ x) :
    IntegrableOn (fun lam : ℝ => (x / (x + lam)) * lam ^ (t - 1)) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hint := (integrableOn_betaConst ht0 ht1).const_mul (x ^ (t - 1))
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun lam : ℝ => (x / (x + lam)) * lam ^ (t - 1)) (c := 0) hx_pos).mp
    simp only [mul_zero] at hcomp
    apply hcomp
    refine IntegrableOn.congr_fun hint ?_ measurableSet_Ioi
    intro s hs
    dsimp only
    have hs0 : 0 < s := hs
    have h1s : (1 + s : ℝ) ≠ 0 := by linarith
    have hxs : x + x * s = x * (1 + s) := by ring
    rw [hxs, Real.mul_rpow hx_pos.le hs0.le]
    field_simp [hx_pos.ne', h1s]

/-- Matrix quadratic form integral representation for `A ≥ 0` and `t ∈ (0, 1)`:
`betaConst t * Re⟨u, A^t u⟩ = ∫_{0}^∞ (Re⟨u, u⟩ - λ Re⟨u, (A + λ I)⁻¹ u⟩) * λ^(t-1) dλ`. -/
lemma matRpow_quadForm_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (u : Fin d → ℂ) :
    let f : ℝ → ℝ := fun lam =>
      ((star u ⬝ᵥ u).re - lam * (star u ⬝ᵥ (matRpow (A + (lam : ℂ) • 1) (-1) *ᵥ u)).re) * lam ^ (t - 1)
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ lam in Set.Ioi (0 : ℝ), f lam) = betaConst t * (star u ⬝ᵥ (matRpow A t *ᵥ u)).re := by
  classical
  intro f
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set v : Fin d → ℂ := star U *ᵥ u
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  -- Express ⟨u, A^t u⟩ in eigenbasis: ∑ i, ‖v i‖² * λ_i^t.
  have hAt_val : (star u ⬝ᵥ (matRpow A t *ᵥ u)).re =
      ∑ i : Fin d, ‖v i‖ ^ 2 * (hA.isHermitian.eigenvalues i) ^ t := by
    simp only [matRpow, hA.isHermitian, ↓reduceDIte]
    have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i =>
        ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) * star U) *ᵥ u) =
        star v ⬝ᵥ (Matrix.diagonal (fun i =>
        ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) *ᵥ v) := by
      simp only [v]
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      change star u ⬝ᵥ ((U * Matrix.diagonal _) * star U) *ᵥ u =
        star u ⬝ᵥ ((Uᴴᴴ * Matrix.diagonal _) * star U) *ᵥ u
      rw [Matrix.conjTranspose_conjTranspose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnorm : (star (v i) * (((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ) * v i)).re =
        ‖v i‖ ^ 2 * (if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t) := by
      have hmul : star (v i) * (((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ) * v i) =
          (((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) * (v i * star (v i)) := by ring
      rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    rw [hnorm]
    split_ifs with hle
    · have h0 : hA.isHermitian.eigenvalues i = 0 := le_antisymm hle (hA.eigenvalues_nonneg i)
      simp [h0, Real.zero_rpow ht0.ne']
    · rfl
  -- Express (A + lam • 1)⁻¹ in the same eigenbasis for lam > 0!
  have hinv_eq : ∀ lam > (0 : ℝ),
      matRpow (A + (lam : ℂ) • 1) (-1) =
        U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * star U := by
    intro lam hlam
    set M := U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * star U
    have hAl_pd : (A + (lam : ℂ) • 1).PosDef :=
      posSemidef_add_posDef hA (posDef_smul_one hlam)
    have hprod : (A + (lam : ℂ) • 1) * M = 1 := by
      have hAl_spec : A + (lam : ℂ) • 1 =
          U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i + lam : ℝ) : ℂ)) * star U := by
        conv_lhs =>
          rw [hA.isHermitian.spectral_theorem]
          simp only [Unitary.conjStarAlgAut_apply]
        calc U * Matrix.diagonal _ * star U + (lam : ℂ) • 1
            = U * Matrix.diagonal _ * star U + U * ((lam : ℂ) • 1) * star U := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUstar]
          _ = U * (Matrix.diagonal _ + (lam : ℂ) • 1) * star U := by
                rw [Matrix.mul_add, Matrix.add_mul]
          _ = U * Matrix.diagonal _ * star U := by
                congr 2; ext i j
                simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
                  Matrix.one_apply, smul_eq_mul, Function.comp_apply]
                split_ifs <;> simp
      rw [hAl_spec]
      set Dp : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i + lam : ℝ) : ℂ))
      set Dm : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ))
      have hDpDm : Dp * Dm = 1 := by
        simp only [Dp, Dm, Matrix.diagonal_mul_diagonal]
        rw [← Matrix.diagonal_one]; congr 1; ext i
        have hpos : 0 < hA.isHermitian.eigenvalues i + lam := by
          linarith [hA.eigenvalues_nonneg i]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
      calc (U * Dp * star U) * (U * Dm * star U)
          = U * (Dp * (star U * U) * Dm) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Dp * Dm) * star U := by rw [hUstarU, Matrix.mul_one]
        _ = 1 := by rw [hDpDm, Matrix.mul_one, hUUstar]
    calc matRpow (A + (lam : ℂ) • 1) (-1)
        = matRpow (A + (lam : ℂ) • 1) (-1) * 1 := (Matrix.mul_one _).symm
      _ = matRpow (A + (lam : ℂ) • 1) (-1) * ((A + (lam : ℂ) • 1) * M) := by rw [hprod]
      _ = (matRpow (A + (lam : ℂ) • 1) (-1) * (A + (lam : ℂ) • 1)) * M := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M := by rw [matRpow_neg_one_mul hAl_pd]
      _ = M := Matrix.one_mul M
  -- Evaluate f lam for lam > 0 as ∑ i, ‖v i‖² * (μ_i / (μ_i + lam)) * lam^(t-1).
  have hf_eq : ∀ lam ∈ Set.Ioi (0 : ℝ),
      f lam = ∑ i : Fin d, ‖v i‖ ^ 2 *
        ((hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam)) * lam ^ (t - 1)) := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam
    have hu_eq : (star u ⬝ᵥ u).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
      have h1 : star u ⬝ᵥ u = star v ⬝ᵥ v := by
        simp only [v]
        have hUU : (star U)ᴴ * star U = 1 := by
          change Uᴴᴴ * star U = 1
          rw [Matrix.conjTranspose_conjTranspose]; exact hUUstar
        rw [star_mulVec_dotProduct_mulVec, hUU, Matrix.one_mulVec]
      rw [h1]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hinv_val : (star u ⬝ᵥ (matRpow (A + (lam : ℂ) • 1) (-1) *ᵥ u)).re =
        ∑ i : Fin d, ‖v i‖ ^ 2 * (hA.isHermitian.eigenvalues i + lam)⁻¹ := by
      rw [hinv_eq lam hlam_pos]
      have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i =>
          (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * star U) *ᵥ u) =
          star v ⬝ᵥ (Matrix.diagonal (fun i =>
          (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) *ᵥ v) := by
        simp only [v]
        rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
        change star u ⬝ᵥ ((U * Matrix.diagonal _) * star U) *ᵥ u =
          star u ⬝ᵥ ((Uᴴᴴ * Matrix.diagonal _) * star U) *ᵥ u
        rw [Matrix.conjTranspose_conjTranspose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (v i) * ((((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ) * v i) =
          ((((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * (v i * star (v i)) := by ring
      rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    simp only [f, hu_eq, hinv_val, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : hA.isHermitian.eigenvalues i + lam ≠ 0 :=
      (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam_pos).ne'
    field_simp [hpos]
    ring
  have hint_sum : IntegrableOn (fun lam => ∑ i : Fin d, ‖v i‖ ^ 2 *
      ((hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam)) * lam ^ (t - 1))) (Set.Ioi 0) :=
    integrableOn_finset_sum Finset.univ fun i _ =>
      (integrableOn_rpow_kernel ht0 ht1 (hA.eigenvalues_nonneg i)).const_mul _
  refine ⟨hint_sum.congr_fun (fun lam hlam => (hf_eq lam hlam).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hf_eq,
    setIntegral_finset_sum Finset.univ (fun i _ =>
      (integrableOn_rpow_kernel ht0 ht1 (hA.eigenvalues_nonneg i)).const_mul _)]
  rw [hAt_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, rpow_integral_rep ht0 ht1 (hA.eigenvalues_nonneg i)]
  ring

/-- **Löwner-Heinz theorem**: for `t ∈ (0, 1)` and `0 ≤ A ≤ B`, `A^t ≤ B^t`. -/
theorem loewner_heinz {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    matRpow A t ≤ matRpow B t := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matRpow_isHermitian B t).sub (matRpow_isHermitian A t), fun u => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  have hA_im : (star u ⬝ᵥ (matRpow A t *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp ((matRpow_posSemidef A t).dotProduct_mulVec_nonneg u)).2.symm
  have hB_im : (star u ⬝ᵥ (matRpow B t *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp ((matRpow_posSemidef B t).dotProduct_mulVec_nonneg u)).2.symm
  rw [Complex.nonneg_iff]
  refine ⟨?_, by simp [hA_im, hB_im]⟩
  simp only [Complex.sub_re, sub_nonneg]
  obtain ⟨hintA, heqA⟩ := matRpow_quadForm_integral hA ht0 ht1 u
  obtain ⟨hintB, heqB⟩ := matRpow_quadForm_integral hB ht0 ht1 u
  have hCpos : 0 < betaConst t := betaConst_pos ht0 ht1
  suffices h : betaConst t * (star u ⬝ᵥ (matRpow A t *ᵥ u)).re ≤
      betaConst t * (star u ⬝ᵥ (matRpow B t *ᵥ u)).re by nlinarith
  rw [← heqA, ← heqB]
  refine setIntegral_mono_on hintA hintB measurableSet_Ioi fun lam hlam => ?_
  have hlam_pos : 0 < lam := hlam
  have hAB_shift : A + (lam : ℂ) • 1 ≤ B + (lam : ℂ) • 1 := by
    rw [Matrix.le_iff, add_sub_add_right_eq_sub]
    exact hAB
  have hanti := matRpow_neg_one_anti (posSemidef_add_posDef hA (posDef_smul_one hlam_pos))
    (posSemidef_add_posDef hB (posDef_smul_one hlam_pos)) hAB_shift
  have hdiff := (Complex.nonneg_iff.mp (hanti.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hlam_pos.le _)

/-- **Hansen-Pedersen operator Jensen inequality for `x ↦ x^t`** (`t ∈ (0, 1)`):
if `∑ V_jᴴ V_j = 1` and each `X_j ≥ 0`, then `∑ V_jᴴ X_j^t V_j ≤ (∑ V_jᴴ X_j V_j)^t`. -/
theorem hansen_pedersen_rpow {d m : ℕ} (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hV : ∑ j : Fin m, (V j)ᴴ * V j = 1)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ j, (X j).PosSemidef)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ j : Fin m, (V j)ᴴ * matRpow (X j) t * V j ≤
      matRpow (∑ j : Fin m, (V j)ᴴ * X j * V j) t := by
  set S := ∑ j : Fin m, (V j)ᴴ * X j * V j
  set L := ∑ j : Fin m, (V j)ᴴ * matRpow (X j) t * V j
  have hS_psd : S.PosSemidef :=
    posSemidef_finset_sum Finset.univ _ fun j _ => (hX j).conjTranspose_mul_mul_same (V j)
  have hL_psd : L.PosSemidef :=
    posSemidef_finset_sum Finset.univ _ fun j _ => (matRpow_posSemidef (X j) t).conjTranspose_mul_mul_same (V j)
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matRpow_isHermitian S t).sub hL_psd.isHermitian, fun u => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  have hL_im : (star u ⬝ᵥ (L *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp (hL_psd.dotProduct_mulVec_nonneg u)).2.symm
  have hS_im : (star u ⬝ᵥ (matRpow S t *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp ((matRpow_posSemidef S t).dotProduct_mulVec_nonneg u)).2.symm
  rw [Complex.nonneg_iff]
  refine ⟨?_, by simp [hL_im, hS_im]⟩
  simp only [Complex.sub_re, sub_nonneg]
  have hCpos : 0 < betaConst t := betaConst_pos ht0 ht1
  suffices h : betaConst t * (star u ⬝ᵥ (L *ᵥ u)).re ≤
      betaConst t * (star u ⬝ᵥ (matRpow S t *ᵥ u)).re by nlinarith
  obtain ⟨hintS, heqS⟩ := matRpow_quadForm_integral hS_psd ht0 ht1 u
  have hL_eq : (star u ⬝ᵥ (L *ᵥ u)).re =
      ∑ j : Fin m, (star (V j *ᵥ u) ⬝ᵥ (matRpow (X j) t *ᵥ (V j *ᵥ u))).re := by
    have : star u ⬝ᵥ (L *ᵥ u) = ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (matRpow (X j) t *ᵥ (V j *ᵥ u)) := by
      simp only [L, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [this, Complex.re_sum]
  rw [hL_eq, Finset.mul_sum, ← heqS]
  have hterms : ∀ j : Fin m,
      betaConst t * (star (V j *ᵥ u) ⬝ᵥ (matRpow (X j) t *ᵥ (V j *ᵥ u))).re =
      ∫ lam in Set.Ioi (0 : ℝ),
        ((star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)).re -
          lam * (star (V j *ᵥ u) ⬝ᵥ (matRpow (X j + (lam : ℂ) • 1) (-1) *ᵥ (V j *ᵥ u))).re) *
          lam ^ (t - 1) :=
    fun j => (matRpow_quadForm_integral (hX j) ht0 ht1 (V j *ᵥ u)).2.symm
  have hint_j : ∀ j : Fin m, IntegrableOn (fun lam : ℝ =>
      ((star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)).re -
        lam * (star (V j *ᵥ u) ⬝ᵥ (matRpow (X j + (lam : ℂ) • 1) (-1) *ᵥ (V j *ᵥ u))).re) *
        lam ^ (t - 1)) (Set.Ioi 0) :=
    fun j => (matRpow_quadForm_integral (hX j) ht0 ht1 (V j *ᵥ u)).1
  simp_rw [hterms]
  rw [← setIntegral_finset_sum Finset.univ (fun j _ => hint_j j)]
  refine setIntegral_mono_on (integrableOn_finset_sum Finset.univ fun j _ => hint_j j)
    hintS measurableSet_Ioi fun lam hlam => ?_
  have hlam_pos : 0 < lam := hlam
  have hS_shift : ∑ j : Fin m, (V j)ᴴ * (X j + (lam : ℂ) • 1) * V j = S + (lam : ℂ) • 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, ← Finset.smul_sum, hV, S]
  have hhp := (hansen_pedersen_inv V hV (fun j => X j + (lam : ℂ) • 1)
    (fun j => posSemidef_add_posDef (hX j) (posDef_smul_one hlam_pos))).2
  rw [hS_shift] at hhp
  have hdiff := (Complex.nonneg_iff.mp (hhp.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
  have hsum_norm : ∑ j : Fin m, (star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)).re = (star u ⬝ᵥ u).re := by
    have : ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u) = star u ⬝ᵥ u := by
      calc ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (V j *ᵥ u)
          = ∑ j : Fin m, star u ⬝ᵥ (((V j)ᴴ * V j) *ᵥ u) :=
              Finset.sum_congr rfl fun j _ => star_mulVec_dotProduct_mulVec (V j) (V j) u u
        _ = star u ⬝ᵥ ((∑ j : Fin m, (V j)ᴴ * V j) *ᵥ u) := by
              rw [Matrix.sum_mulVec, dotProduct_sum]
        _ = star u ⬝ᵥ u := by rw [hV, Matrix.one_mulVec]
    rw [← this, Complex.re_sum]
  have hsum_inv : ∑ j : Fin m, (star (V j *ᵥ u) ⬝ᵥ (matRpow (X j + (lam : ℂ) • 1) (-1) *ᵥ (V j *ᵥ u))).re =
      (star u ⬝ᵥ ((∑ j : Fin m, (V j)ᴴ * matRpow (X j + (lam : ℂ) • 1) (-1) * V j) *ᵥ u)).re := by
    have : ∑ j : Fin m, star (V j *ᵥ u) ⬝ᵥ (matRpow (X j + (lam : ℂ) • 1) (-1) *ᵥ (V j *ᵥ u)) =
        star u ⬝ᵥ ((∑ j : Fin m, (V j)ᴴ * matRpow (X j + (lam : ℂ) • 1) (-1) * V j) *ᵥ u) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← this, Complex.re_sum]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_norm, ← Finset.mul_sum, hsum_inv]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hlam_pos.le _)

/-- **Operator concavity of `x ↦ x^t`** (`t ∈ (0, 1)`):
for `A, B ≥ 0` and `θ ∈ [0, 1]`, `(1 - θ) A^t + θ B^t ≤ ((1 - θ) A + θ B)^t`. -/
theorem matRpow_operator_concave {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t θ : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ : ℝ) : ℂ) • matRpow A t + (θ : ℂ) • matRpow B t ≤
      matRpow (((1 - θ : ℝ) : ℂ) • A + (θ : ℂ) • B) t := by
  let V : Fin 2 → Matrix (Fin d) (Fin d) ℂ :=
    ![((Real.sqrt (1 - θ) : ℝ) : ℂ) • 1, ((Real.sqrt θ : ℝ) : ℂ) • 1]
  let X : Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![A, B]
  have hV : ∑ j : Fin 2, (V j)ᴴ * V j = 1 := by
    rw [Fin.sum_univ_two]
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hθ1), Real.mul_self_sqrt hθ0,
      ← Complex.ofReal_add]
    simp
  have hhp := hansen_pedersen_rpow V hV X (fun j => by fin_cases j <;> assumption) ht0 ht1
  have hL : ∑ j : Fin 2, (V j)ᴴ * matRpow (X j) t * V j =
      ((1 - θ : ℝ) : ℂ) • matRpow A t + (θ : ℂ) • matRpow B t := by
    rw [Fin.sum_univ_two]
    simp only [V, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hθ1), Real.mul_self_sqrt hθ0]
  have hR : ∑ j : Fin 2, (V j)ᴴ * X j * V j = ((1 - θ : ℝ) : ℂ) • A + (θ : ℂ) • B := by
    rw [Fin.sum_univ_two]
    simp only [V, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hθ1), Real.mul_self_sqrt hθ0]
  rwa [hL, hR] at hhp

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
