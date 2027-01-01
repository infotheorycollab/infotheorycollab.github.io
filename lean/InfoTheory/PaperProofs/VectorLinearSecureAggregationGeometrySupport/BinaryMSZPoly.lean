import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear

/-!
# Multivariate Polynomial Multiplicity, Determinantal Multiplicity, and Binary MSZ

Proves:
- `mvPolyMult`: vanishing multiplicity of a multivariate polynomial at a point.
- `det_matrix_mult_ge_nullity` (Theorem 4(a) / Theorem 2(a) tool): for any field `K` and any
  polynomial matrix `M ∈ K[x]^{L × L}` with `det M ≠ 0`, `L - rank(M(p)) ≤ mvPolyMult (det M) p`.
- `binary_msz` (Theorem 2(a), Eq. (6)): for any field `K` of characteristic `2`, `d ≥ 1`, and
  nonzero `g ∈ K[x_1, ..., x_d]` of total degree `≤ D`, `∑_{p ∈ F_2^d} mult_p(g) ≤ 2^{d-1} D`.
-/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

open scoped BigOperators
open MvPolynomial Matrix

section Multiplicity

variable {σ : Type*} {K : Type*} [Field K]

/-- Shift a multivariate polynomial `g` to be centered at `p`: `g(X + p)`. -/
noncomputable def shiftPoly (g : MvPolynomial σ K) (p : σ → K) : MvPolynomial σ K :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (p i)) g

/-- Total degree of a monomial `m : σ →₀ ℕ`. -/
abbrev monomDeg (m : σ →₀ ℕ) : ℕ :=
  Finsupp.degree m

/-- Vanishing multiplicity of `g` at `p`: the minimum total degree of a nonzero monomial in
`g(X + p)` (and `0` if `g = 0`). -/
noncomputable def mvPolyMult (g : MvPolynomial σ K) (p : σ → K) : ℕ :=
  if h : (shiftPoly g p).support.Nonempty then
    ((shiftPoly g p).support.image monomDeg).min' (h.image monomDeg)
  else 0

lemma shiftPoly_mul (g h : MvPolynomial σ K) (p : σ → K) :
    shiftPoly (g * h) p = shiftPoly g p * shiftPoly h p :=
  map_mul _ g h

lemma shiftPoly_add (g h : MvPolynomial σ K) (p : σ → K) :
    shiftPoly (g + h) p = shiftPoly g p + shiftPoly h p :=
  map_add _ g h

lemma shiftPoly_C (c : K) (p : σ → K) :
    shiftPoly (MvPolynomial.C c) p = MvPolynomial.C c := by
  simp [shiftPoly]

lemma shiftPoly_X (i : σ) (p : σ → K) :
    shiftPoly (MvPolynomial.X i) p = MvPolynomial.X i + MvPolynomial.C (p i) := by
  simp [shiftPoly]

lemma aeval_comp_aeval {τ ρ : Type*} (f : τ → MvPolynomial ρ K) (g : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    MvPolynomial.aeval f (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval f (g i)) p := by
  refine MvPolynomial.induction_on (motive := fun p =>
    MvPolynomial.aeval f (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval f (g i)) p) p ?_ ?_ ?_
  · intro a; simp
  · intro p₁ p₂ h1 h2; rw [map_add, map_add, map_add, h1, h2]
  · intro p₁ i h1; rw [map_mul, map_mul, map_mul, h1, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

lemma eval_comp_aeval {τ : Type*} (q : τ → K) (g : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    MvPolynomial.eval q (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval q (g i)) p := by
  refine MvPolynomial.induction_on (motive := fun p =>
    MvPolynomial.eval q (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval q (g i)) p) p ?_ ?_ ?_
  · intro a; simp
  · intro p₁ p₂ h1 h2; rw [map_add, map_add, map_add, h1, h2]
  · intro p₁ i h1; rw [map_mul, map_mul, map_mul, h1, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

lemma shiftPoly_shiftPoly (g : MvPolynomial σ K) (p q : σ → K) :
    shiftPoly (shiftPoly g p) q = shiftPoly g (fun i => p i + q i) := by
  unfold shiftPoly
  rw [aeval_comp_aeval]
  congr 1
  ext i
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [add_assoc, add_comm (MvPolynomial.C (q i)), ← MvPolynomial.C_add]

lemma shiftPoly_eq_zero_iff (g : MvPolynomial σ K) (p : σ → K) :
    shiftPoly g p = 0 ↔ g = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun f => shiftPoly f (fun i => -p i)) h
    rw [shiftPoly_shiftPoly] at h2
    have h3 : (fun i => p i + -p i) = 0 := by ext i; simp
    rw [h3] at h2
    have h4 : shiftPoly g 0 = g := by
      unfold shiftPoly
      have : (fun i : σ => MvPolynomial.X i + MvPolynomial.C ((0 : σ → K) i)) =
          (fun i : σ => MvPolynomial.X i) := by ext i; simp
      rw [this]
      exact MvPolynomial.aeval_X_left_apply g
    rw [h4] at h2
    simpa [shiftPoly] using h2
  · rintro rfl
    simp [shiftPoly]

lemma monomDeg_add (m₁ m₂ : σ →₀ ℕ) :
    monomDeg (m₁ + m₂) = monomDeg m₁ + monomDeg m₂ :=
  map_add Finsupp.degree m₁ m₂

lemma monomDeg_zero : monomDeg (0 : σ →₀ ℕ) = 0 :=
  map_zero Finsupp.degree

lemma monomDeg_single (i : σ) (n : ℕ) : monomDeg (Finsupp.single i n) = n :=
  Finsupp.degree_single i n

lemma monomDeg_eq_zero_iff (m : σ →₀ ℕ) : monomDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hle : m i ≤ monomDeg m := by
      rw [monomDeg, Finsupp.degree]
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · simp only [Finsupp.mem_support_iff, not_not] at hi; simp [hi]
    have h0 : m i = 0 := by omega
    simpa using h0
  · rintro rfl; exact monomDeg_zero

lemma le_mvPolyMult_iff {g : MvPolynomial σ K} {p : σ → K} {k : ℕ} (hg : g ≠ 0) :
    k ≤ mvPolyMult g p ↔ ∀ m ∈ (shiftPoly g p).support, k ≤ monomDeg m := by
  have hne : (shiftPoly g p).support.Nonempty := by
    rw [MvPolynomial.support_nonempty, ne_eq, shiftPoly_eq_zero_iff]
    exact hg
  unfold mvPolyMult
  rw [dif_pos hne]
  simp only [Finset.le_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

lemma mvPolyMult_le_of_mem_support {g : MvPolynomial σ K} {p : σ → K} {m : σ →₀ ℕ}
    (hm : m ∈ (shiftPoly g p).support) : mvPolyMult g p ≤ monomDeg m := by
  have hne : (shiftPoly g p).support.Nonempty := ⟨m, hm⟩
  unfold mvPolyMult
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem monomDeg hm)

lemma eval_zero_shiftPoly (g : MvPolynomial σ K) (p : σ → K) :
    MvPolynomial.eval 0 (shiftPoly g p) = MvPolynomial.eval p g := by
  unfold shiftPoly
  rw [eval_comp_aeval]
  have hfun : (fun i : σ => MvPolynomial.eval 0 (MvPolynomial.X i + MvPolynomial.C (p i))) = p := by
    ext i; simp
  rw [hfun]

lemma coeff_zero_shiftPoly (g : MvPolynomial σ K) (p : σ → K) :
    (shiftPoly g p).coeff 0 = MvPolynomial.eval p g := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_zero_shiftPoly]

lemma mvPolyMult_pos_iff {g : MvPolynomial σ K} {p : σ → K} (hg : g ≠ 0) :
    1 ≤ mvPolyMult g p ↔ MvPolynomial.eval p g = 0 := by
  rw [le_mvPolyMult_iff hg]
  constructor
  · intro h
    by_contra hne
    have h0 : (0 : σ →₀ ℕ) ∈ (shiftPoly g p).support := by
      rw [MvPolynomial.mem_support_iff, coeff_zero_shiftPoly]
      exact hne
    have := h 0 h0
    simp [monomDeg_zero] at this
  · intro h m hm
    by_contra hlt
    have hm0 : monomDeg m = 0 := by omega
    rw [monomDeg_eq_zero_iff] at hm0
    rw [hm0, MvPolynomial.mem_support_iff, coeff_zero_shiftPoly] at hm
    exact hm h

lemma mvPolyMult_mul {g h : MvPolynomial σ K} {p : σ → K} (hg : g ≠ 0) (hh : h ≠ 0) :
    mvPolyMult (g * h) p = mvPolyMult g p + mvPolyMult h p := by
  classical
  set f₁ := shiftPoly g p
  set f₂ := shiftPoly h p
  have hf₁ : f₁ ≠ 0 := (shiftPoly_eq_zero_iff g p).not.mpr hg
  have hf₂ : f₂ ≠ 0 := (shiftPoly_eq_zero_iff h p).not.mpr hh
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  set d₁ := mvPolyMult g p
  set d₂ := mvPolyMult h p
  apply le_antisymm
  · set p₁ := MvPolynomial.homogeneousComponent d₁ f₁
    set p₂ := MvPolynomial.homogeneousComponent d₂ f₂
    have hp₁ : p₁ ≠ 0 := by
      have hne : f₁.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₁
      have hmem : d₁ ∈ f₁.support.image monomDeg := by
        have : d₁ = (f₁.support.image monomDeg).min' (hne.image monomDeg) := by
          dsimp only [d₁, mvPolyMult]; rw [dif_pos hne]
        rw [this]
        exact Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨m, hm, hmd⟩
      intro hz
      have := congrArg (fun f : MvPolynomial σ K => f.coeff m) hz
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd] at this
      exact (MvPolynomial.mem_support_iff.mp hm) this
    have hp₂ : p₂ ≠ 0 := by
      have hne : f₂.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₂
      have hmem : d₂ ∈ f₂.support.image monomDeg := by
        have : d₂ = (f₂.support.image monomDeg).min' (hne.image monomDeg) := by
          dsimp only [d₂, mvPolyMult]; rw [dif_pos hne]
        rw [this]
        exact Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨m, hm, hmd⟩
      intro hz
      have := congrArg (fun f : MvPolynomial σ K => f.coeff m) hz
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd] at this
      exact (MvPolynomial.mem_support_iff.mp hm) this
    have hprod_ne : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁ hp₂
    rcases MvPolynomial.support_nonempty.mpr hprod_ne with ⟨m, hm⟩
    have hm_deg : monomDeg m = d₁ + d₂ := by
      have hhom : (p₁ * p₂).IsHomogeneous (d₁ + d₂) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous d₁ f₁).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous d₂ f₂)
      have hw := hhom (MvPolynomial.mem_support_iff.mp hm)
      rw [monomDeg, Finsupp.degree_eq_weight_one]
      exact hw
    have hcoeff_eq : (f₁ * f₂).coeff m = (p₁ * p₂).coeff m := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_add : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hx_deg : monomDeg x.1 + monomDeg x.2 = d₁ + d₂ := by
        rw [← monomDeg_add, hx_add, hm_deg]
      by_cases h1 : x.1 ∈ f₁.support
      · by_cases h2 : x.2 ∈ f₂.support
        · have hd1 : d₁ ≤ monomDeg x.1 := mvPolyMult_le_of_mem_support h1
          have hd2 : d₂ ≤ monomDeg x.2 := mvPolyMult_le_of_mem_support h2
          have heq1 : monomDeg x.1 = d₁ := by omega
          have heq2 : monomDeg x.2 = d₂ := by omega
          simp [p₁, p₂, MvPolynomial.coeff_homogeneousComponent, heq1, heq2]
        · rw [MvPolynomial.mem_support_iff, not_not] at h2
          simp [p₂, MvPolynomial.coeff_homogeneousComponent, h2]
      · rw [MvPolynomial.mem_support_iff, not_not] at h1
        simp [p₁, MvPolynomial.coeff_homogeneousComponent, h1]
    have hm_in : m ∈ (shiftPoly (g * h) p).support := by
      rw [shiftPoly_mul, MvPolynomial.mem_support_iff, hcoeff_eq]
      exact MvPolynomial.mem_support_iff.mp hm
    exact (mvPolyMult_le_of_mem_support hm_in).trans_eq hm_deg
  · rw [le_mvPolyMult_iff hgh]
    intro m hm
    rw [shiftPoly_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨m₁, m₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h1 : m₁ ∈ f₁.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : m₂ ∈ f₂.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hdeg1 : d₁ ≤ monomDeg m₁ := mvPolyMult_le_of_mem_support h1
    have hdeg2 : d₂ ≤ monomDeg m₂ := mvPolyMult_le_of_mem_support h2
    rw [← Finset.mem_antidiagonal.mp hadd, monomDeg_add]
    exact Nat.add_le_add hdeg1 hdeg2

lemma totalDegree_shiftPoly_le (g : MvPolynomial σ K) (p : σ → K) :
    (shiftPoly g p).totalDegree ≤ g.totalDegree := by
  classical
  have hsum : shiftPoly g p = ∑ s ∈ g.support, shiftPoly (MvPolynomial.monomial s (g.coeff s)) p := by
    conv_lhs => rw [g.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine (totalDegree_finset_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hmon : MvPolynomial.monomial s (g.coeff s) =
      MvPolynomial.C (g.coeff s) * s.prod (fun i n => MvPolynomial.X i ^ n) := by
    rw [MvPolynomial.monomial_eq]
  rw [hmon, shiftPoly_mul, shiftPoly_C]
  have hfp : shiftPoly (s.prod fun i n => MvPolynomial.X i ^ n) p =
      s.prod (fun i n => shiftPoly (MvPolynomial.X i ^ n) p) :=
    map_finsuppProd (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (p i))) s _
  rw [hfp]
  calc (MvPolynomial.C (g.coeff s) *
          s.prod (fun i n => shiftPoly (MvPolynomial.X i ^ n) p)).totalDegree
      ≤ (MvPolynomial.C (g.coeff s)).totalDegree +
          (s.prod (fun i n => shiftPoly (MvPolynomial.X i ^ n) p)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + s.sum (fun i n => (shiftPoly (MvPolynomial.X i ^ n) p).totalDegree) := by
        gcongr
        · simp
        · exact totalDegree_finset_prod_le _ _
    _ ≤ s.sum (fun i n => n) := by
        rw [zero_add]
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only
        rw [show shiftPoly (MvPolynomial.X i ^ s i) p = (shiftPoly (MvPolynomial.X i) p) ^ s i from
          map_pow _ _ _, shiftPoly_X]
        calc ((MvPolynomial.X i + MvPolynomial.C (p i)) ^ s i).totalDegree
            ≤ s i * (MvPolynomial.X i + MvPolynomial.C (p i)).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
          _ ≤ s i * 1 := by
              gcongr
              calc (MvPolynomial.X i + MvPolynomial.C (p i)).totalDegree
                  ≤ max (MvPolynomial.X i : MvPolynomial σ K).totalDegree
                        (MvPolynomial.C (p i) : MvPolynomial σ K).totalDegree :=
                    MvPolynomial.totalDegree_add _ _
                _ ≤ 1 := by simp
          _ = s i := mul_one _
    _ ≤ g.totalDegree := MvPolynomial.le_totalDegree hs

lemma mvPolyMult_le_totalDegree {g : MvPolynomial σ K} {p : σ → K} (hg : g ≠ 0) :
    mvPolyMult g p ≤ g.totalDegree := by
  have hne : (shiftPoly g p).support.Nonempty := by
    rw [MvPolynomial.support_nonempty, ne_eq, shiftPoly_eq_zero_iff]; exact hg
  rcases hne with ⟨m, hm⟩
  exact (mvPolyMult_le_of_mem_support hm).trans
    ((MvPolynomial.le_totalDegree hm).trans (totalDegree_shiftPoly_le g p))

/-- Helper: if `m ∈ (∏ i ∈ s, f i).support`, then `m` is a sum of monomials in `(f i).support`. -/
lemma exists_sum_of_mem_support_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ K) {m : σ →₀ ℕ}
    (hm : m ∈ (∏ i ∈ s, f i).support) :
    ∃ g : ι → (σ →₀ ℕ), (∀ i ∈ s, g i ∈ (f i).support) ∧ ∑ i ∈ s, g i = m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      by_contra h
      rw [if_neg (Ne.symm h)] at hm
      exact hm rfl
    exact ⟨fun _ => 0, by simp, by simp [hm0]⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨m₁, m₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hm1 : m₁ ∈ (f a).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hm2 : m₂ ∈ (∏ i ∈ s, f i).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    obtain ⟨g, hg, hsum⟩ := ih hm2
    refine ⟨Function.update g a m₁, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hm1
      · have hne_a : i ≠ a := fun h => ha (h ▸ his)
        simpa [Function.update_of_ne hne_a] using hg i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have : ∑ i ∈ s, Function.update g a m₁ i = ∑ i ∈ s, g i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      rw [this, hsum, Finset.mem_antidiagonal.mp hadd]

/-- **Determinantal Multiplicity Bound (Theorem 4(a) / Theorem 2(a) tool):**
For any field `K`, any polynomial matrix `M ∈ K[x]^{L × L}` with `det M ≠ 0`, and any point
`p : σ → K`, the vanishing multiplicity of `det M` at `p` is at least the nullity
`L - rank(M(p))`. -/
theorem det_matrix_mult_ge_nullity {L : ℕ}
    (M : Matrix (Fin L) (Fin L) (MvPolynomial σ K)) (p : σ → K) (hdet : M.det ≠ 0) :
    L - (M.map (MvPolynomial.eval p)).rank ≤ mvPolyMult M.det p := by
  classical
  set Mp : Matrix (Fin L) (Fin L) K := M.map (MvPolynomial.eval p)
  set k : ℕ := L - Mp.rank
  set kerT : Submodule K (Fin L → K) := LinearMap.ker (Matrix.mulVecLin Mpᵀ)
  have hker_dim : Module.finrank K kerT = k := by
    have hrn : Module.finrank K (LinearMap.range (Matrix.mulVecLin Mpᵀ)) +
        Module.finrank K kerT = L := by
      simpa [kerT, Module.finrank_fin_fun] using
        LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mpᵀ)
    have hrk : Module.finrank K (LinearMap.range (Matrix.mulVecLin Mpᵀ)) = Mp.rank := by
      rw [← Matrix.rank_transpose Mp]
      rfl
    rw [hrk] at hrn
    dsimp only [k]
    omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl kerT
  have hW_dim : Module.finrank K W = L - k := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [Module.finrank_fin_fun, hker_dim] at hsum
    omega
  have hk_le : k ≤ L := Nat.sub_le L Mp.rank
  let bKer : Module.Basis (Fin k) K kerT :=
    (Module.finBasis K kerT).reindex (finCongr hker_dim)
  let bW : Module.Basis (Fin (L - k)) K W :=
    (Module.finBasis K W).reindex (finCongr hW_dim)
  let eFin : Fin k ⊕ Fin (L - k) ≃ Fin L :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk_le))
  let bAll : Module.Basis (Fin L) K (Fin L → K) :=
    ((bKer.prod bW).map (Submodule.prodEquivOfIsCompl kerT W hW)).reindex eFin
  let U : Matrix (Fin L) (Fin L) K := Matrix.of fun i => bAll i
  have hU_det : U.det ≠ 0 := by
    rw [← Matrix.det_transpose U]
    intro h0
    obtain ⟨v, hv_ne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlc : ∑ i : Fin L, v i • bAll i = 0 := by
      ext j
      have := congrFun hmv j
      simpa [U, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using this
    have hv0 : v = 0 := by
      ext i
      exact Fintype.linearIndependent_iff.mp bAll.linearIndependent v hlc i
    exact hv_ne hv0
  have hUMp_zero : ∀ i : Fin L, i.val < k → ∀ j : Fin L, (U * Mp) i j = 0 := by
    intro i hi j
    have hi_eq : eFin.symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply eFin.injective
      simp [eFin]
    have hrow_mem : U i ∈ kerT := by
      change bAll i ∈ kerT
      simp only [bAll, Module.Basis.reindex_apply, hi_eq, Module.Basis.map_apply,
        Module.Basis.prod_apply]
      change (bKer ⟨i.val, hi⟩ : Fin L → K) + 0 ∈ kerT
      simp
    have hmv : Mpᵀ.mulVec (U i) = 0 := LinearMap.mem_ker.mp hrow_mem
    have := congrFun hmv j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  let N : Matrix (Fin L) (Fin L) (MvPolynomial σ K) :=
    U.map MvPolynomial.C * M.map (fun f => shiftPoly f p)
  have hN_det : N.det = MvPolynomial.C U.det * shiftPoly M.det p := by
    rw [Matrix.det_mul]
    have h1 : (U.map (MvPolynomial.C (σ := σ))).det = MvPolynomial.C U.det := by
      simpa using (RingHom.map_det (MvPolynomial.C (σ := σ)) U).symm
    have h2 : (M.map (fun f => shiftPoly f p)).det = shiftPoly M.det p := by
      let φ : MvPolynomial σ K →+* MvPolynomial σ K :=
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (p i))).toRingHom
      simpa [shiftPoly, φ] using (RingHom.map_det φ M).symm
    rw [h1, h2]
  have hN_const : ∀ i : Fin L, i.val < k → ∀ j : Fin L, (N i j).coeff 0 = 0 := by
    intro i hi j
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hev : MvPolynomial.eval 0 (N i j) = (U * Mp) i j := by
      simp only [N, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
        MvPolynomial.eval_C, eval_zero_shiftPoly, Mp]
    rw [hev]
    exact hUMp_zero i hi j
  rw [le_mvPolyMult_iff hdet]
  intro m hm
  have hmN : m ∈ N.det.support := by
    rw [hN_det, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
    exact mul_ne_zero hU_det (MvPolynomial.mem_support_iff.mp hm)
  rw [Matrix.det_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hmN
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmN
  have hprod_ne : (∏ i : Fin L, N (τ i) i).coeff m ≠ 0 := by
    intro h0
    apply hτ
    rw [Units.smul_def, MvPolynomial.coeff_smul, h0, smul_zero]
  have hm_prod : m ∈ (∏ i : Fin L, N (τ i) i).support :=
    MvPolynomial.mem_support_iff.mpr hprod_ne
  obtain ⟨g, hg, hsum⟩ := exists_sum_of_mem_support_prod Finset.univ (fun i => N (τ i) i) hm_prod
  rw [← hsum]
  have hdeg_sum : monomDeg (∑ i : Fin L, g i) = ∑ i : Fin L, monomDeg (g i) := by
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp [monomDeg_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, monomDeg_add, ih, Finset.sum_insert ha]
  rw [hdeg_sum]
  let S : Finset (Fin L) := Finset.univ.filter (fun i => (τ i).val < k)
  have hS_card : S.card = k := by
    have hbij : S.card = (Finset.univ.filter (fun j : Fin L => j.val < k)).card := by
      refine Finset.card_bij (fun i _ => τ i) (fun i hi => by simpa [S] using hi)
        (fun i₁ _ i₂ _ h => τ.injective h) (fun j hj => ⟨τ.symm j, by simpa [S] using hj, by simp⟩)
    rw [hbij]
    have hcard : (Finset.univ.filter (fun j : Fin L => j.val < k)).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.val) (fun j hj => by simpa using hj)
        (fun j₁ _ j₂ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk_le⟩,
          by simpa using Finset.mem_range.mp hn, rfl⟩)
    rw [hcard, Finset.card_range]
  calc k = ∑ _i ∈ S, 1 := by simp [hS_card]
    _ ≤ ∑ i ∈ S, monomDeg (g i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hlt : (τ i).val < k := (Finset.mem_filter.mp hi).2
        have hgi_ne : g i ≠ 0 := by
          intro h0
          have := hg i (Finset.mem_univ i)
          rw [h0, MvPolynomial.mem_support_iff] at this
          exact this (hN_const (τ i) hlt i)
        by_contra hlt1
        have h0 : monomDeg (g i) = 0 := by omega
        exact hgi_ne ((monomDeg_eq_zero_iff (g i)).mp h0)
    _ ≤ ∑ i : Fin L, monomDeg (g i) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Over a field, `totalDegree (f₁ * f₂) = totalDegree f₁ + totalDegree f₂` for nonzero polynomials. -/
lemma totalDegree_mul_eq {f₁ f₂ : MvPolynomial σ K} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (f₁ * f₂).totalDegree = f₁.totalDegree + f₂.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul f₁ f₂)
  set d₁ := f₁.totalDegree
  set d₂ := f₂.totalDegree
  set p₁ := MvPolynomial.homogeneousComponent d₁ f₁
  set p₂ := MvPolynomial.homogeneousComponent d₂ f₂
  have hp₁ : p₁ ≠ 0 := by
    have hne : f₁.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₁
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f₁.support hne (fun s => s.sum fun _ k => k)
    intro hz
    have := congrArg (fun f : MvPolynomial σ K => f.coeff m) hz
    have hdeg : monomDeg m = d₁ := hmd.symm
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this
  have hp₂ : p₂ ≠ 0 := by
    have hne : f₂.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₂
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f₂.support hne (fun s => s.sum fun _ k => k)
    intro hz
    have := congrArg (fun f : MvPolynomial σ K => f.coeff m) hz
    have hdeg : monomDeg m = d₂ := hmd.symm
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this
  rcases MvPolynomial.support_nonempty.mpr (mul_ne_zero hp₁ hp₂) with ⟨m, hm⟩
  have hm_deg : monomDeg m = d₁ + d₂ := by
    have hw := ((MvPolynomial.homogeneousComponent_isHomogeneous d₁ f₁).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous d₂ f₂)) (MvPolynomial.mem_support_iff.mp hm)
    rw [monomDeg, Finsupp.degree_eq_weight_one]
    exact hw
  have hcoeff_eq : (f₁ * f₂).coeff m = (p₁ * p₂).coeff m := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_deg : monomDeg x.1 + monomDeg x.2 = d₁ + d₂ := by
      rw [← monomDeg_add, Finset.mem_antidiagonal.mp hx, hm_deg]
    by_cases h1 : x.1 ∈ f₁.support
    · by_cases h2 : x.2 ∈ f₂.support
      · have hd1 : monomDeg x.1 ≤ d₁ := MvPolynomial.le_totalDegree h1
        have hd2 : monomDeg x.2 ≤ d₂ := MvPolynomial.le_totalDegree h2
        have heq1 : monomDeg x.1 = d₁ := by omega
        have heq2 : monomDeg x.2 = d₂ := by omega
        simp [p₁, p₂, MvPolynomial.coeff_homogeneousComponent, heq1, heq2]
      · rw [MvPolynomial.mem_support_iff, not_not] at h2
        simp [p₂, MvPolynomial.coeff_homogeneousComponent, h2]
    · rw [MvPolynomial.mem_support_iff, not_not] at h1
      simp [p₁, MvPolynomial.coeff_homogeneousComponent, h1]
  have hm_in : m ∈ (f₁ * f₂).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp hm
  exact hm_deg ▸ MvPolynomial.le_totalDegree hm_in

end Multiplicity

section BinaryMSZ

variable {K : Type*} [Field K] [CharP K 2]

/-- Canonical ring homomorphism `𝔽₂ →+* K` for any field `K` of characteristic `2`. -/
def castF2 (K : Type*) [Field K] [CharP K 2] : ZMod 2 →+* K :=
  ZMod.castHom (dvd_refl 2) K

lemma castF2_ne_zero_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : castF2 K a ≠ 0 := by
  fin_cases a
  · exact absurd rfl ha
  · change castF2 K 1 ≠ 0
    rw [map_one]
    exact one_ne_zero

lemma castF2_neg (x : K) : -x = x := CharTwo.neg_eq x

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Affine hyperplane linear form `L_{v,c}(x) = ∑ i, v_i x_i + c` in characteristic `2`. -/
noncomputable def hypForm {d : ℕ} (v : Fin d → ZMod 2) (c : ZMod 2) : MvPolynomial (Fin d) K :=
  (∑ i : Fin d, MvPolynomial.C (castF2 K (v i)) * MvPolynomial.X i) + MvPolynomial.C (castF2 K c)

lemma eval_hypForm {d : ℕ} (v : Fin d → ZMod 2) (c : ZMod 2) (p : Fin d → ZMod 2) :
    MvPolynomial.eval (fun i => castF2 K (p i)) (hypForm (K := K) v c) =
      castF2 K ((∑ i : Fin d, v i * p i) + c) := by
  simp [hypForm, map_add, map_sum, map_mul]

lemma hypForm_coeff_single {d : ℕ} (v : Fin d → ZMod 2) (c : ZMod 2) (i₀ : Fin d) :
    (hypForm (K := K) v c).coeff (Finsupp.single i₀ 1) = castF2 K (v i₀) := by
  unfold hypForm
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
  have h1 : (0 : Fin d →₀ ℕ) ≠ Finsupp.single i₀ 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [if_neg h1, add_zero]
  rw [Finset.sum_eq_single i₀]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_pos rfl, mul_one]
  · intro x _ hne
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    have : Finsupp.single x 1 ≠ Finsupp.single i₀ 1 := fun h => by
      have hx := congrArg (fun f : Fin d →₀ ℕ => f x) h
      simp [Finsupp.single_apply, hne] at hx
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma hypForm_ne_zero {d : ℕ} {v : Fin d → ZMod 2} (hv : v ≠ 0) (c : ZMod 2) :
    hypForm (K := K) v c ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  intro h0
  have hc := congrArg (fun f : MvPolynomial (Fin d) K => f.coeff (Finsupp.single i₀ 1)) h0
  rw [hypForm_coeff_single, MvPolynomial.coeff_zero] at hc
  exact castF2_ne_zero_of_ne_zero hi₀ hc

lemma totalDegree_hypForm {d : ℕ} {v : Fin d → ZMod 2} (hv : v ≠ 0) (c : ZMod 2) :
    (hypForm (K := K) v c).totalDegree = 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finset_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hm : Finsupp.single i₀ 1 ∈ (hypForm (K := K) v c).support := by
      rw [MvPolynomial.mem_support_iff, hypForm_coeff_single]
      exact castF2_ne_zero_of_ne_zero hi₀
    have := MvPolynomial.le_totalDegree hm
    simpa [monomDeg_single] using this

lemma mvPolyMult_hypForm {d : ℕ} {v : Fin d → ZMod 2} (hv : v ≠ 0) (c : ZMod 2)
    (p : Fin d → ZMod 2) :
    mvPolyMult (hypForm (K := K) v c) (fun i => castF2 K (p i)) =
      if (∑ i, v i * p i) = c then 1 else 0 := by
  have hne := hypForm_ne_zero (K := K) hv c
  split_ifs with h
  · apply le_antisymm
    · exact (mvPolyMult_le_totalDegree hne).trans_eq (totalDegree_hypForm hv c)
    · rw [mvPolyMult_pos_iff hne, eval_hypForm, h, zmod2_add_self, map_zero]
  · by_contra hne0
    have h1 : 1 ≤ mvPolyMult (hypForm (K := K) v c) (fun i => castF2 K (p i)) := by omega
    rw [mvPolyMult_pos_iff hne, eval_hypForm] at h1
    apply h
    have hsum0 : (∑ i, v i * p i) + c = 0 := by
      by_contra hnz
      exact castF2_ne_zero_of_ne_zero hnz h1
    calc ∑ i, v i * p i = (∑ i, v i * p i) + (c + c) := by rw [zmod2_add_self, add_zero]
      _ = ((∑ i, v i * p i) + c) + c := by rw [add_assoc]
      _ = c := by rw [hsum0, zero_add]

/-- Helper: univariate case `d = 1` of binary multiplicity Schwarz--Zippel. -/
lemma binary_msz_one {D : ℕ} (g : MvPolynomial (Fin 1) K) (hg : g ≠ 0) (hD : g.totalDegree ≤ D) :
    ∑ p : Fin 1 → ZMod 2, mvPolyMult g (fun i => castF2 K (p i)) ≤ D := by
  classical
  let φ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X)
  let ψ : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
  have hψφ : ∀ f, ψ (φ f) = f := by
    intro f
    refine MvPolynomial.induction_on (motive := fun f => ψ (φ f) = f) f
      (fun a => by simp [φ, ψ])
      (fun p q hp hq => by rw [map_add, map_add, hp, hq])
      (fun p i hp => by
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [map_mul, map_mul, hp, show φ (MvPolynomial.X 0) = Polynomial.X by simp [φ],
          show ψ Polynomial.X = MvPolynomial.X 0 by simp [ψ]])
  set P := φ g
  have hP_ne : P ≠ 0 := by
    intro h0
    have h0' : φ g = 0 := h0
    exact hg (by rw [← hψφ g, h0', map_zero])
  have hP_deg : P.natDegree ≤ D := by
    refine le_trans ?_ hD
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hPg : P = ∑ s ∈ g.support, Polynomial.C (g.coeff s) * Polynomial.X ^ (s 0) := by
      have h1 : P = ∑ s ∈ g.support, φ (MvPolynomial.monomial s (g.coeff s)) := by
        dsimp only [P]; conv_lhs => rw [g.as_sum]; exact map_sum _ _ _
      rw [h1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
        map_finsuppProd]
      have hprod : s.prod (fun i k => φ (MvPolynomial.X i ^ k)) = Polynomial.X ^ (s 0) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp [φ]
      simpa using congrArg (Polynomial.C (g.coeff s) * ·) hprod
    rw [hPg]
    have hcoeff_sum : (∑ s ∈ g.support, Polynomial.C (g.coeff s) * Polynomial.X ^ (s 0)).coeff n =
        ∑ s ∈ g.support, (Polynomial.C (g.coeff s) * Polynomial.X ^ (s 0)).coeff n :=
      map_sum (Polynomial.lcoeff K n) _ _
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hs_le : s 0 ≤ g.totalDegree := by
      have := MvPolynomial.le_totalDegree hs
      have heq : (s.sum fun _ k => k) = s 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
      omega
    have hne_n : n ≠ s 0 := by omega
    simp [hne_n]
  have hmult_le : ∀ a : K, mvPolyMult g (fun _ => a) ≤ P.rootMultiplicity a := by
    intro a
    rw [Polynomial.le_rootMultiplicity_iff hP_ne]
    set k := mvPolyMult g (fun _ => a)
    have hshift : shiftPoly g (fun _ => a) =
        ∑ m ∈ (shiftPoly g (fun _ => a)).support,
          MvPolynomial.C ((shiftPoly g (fun _ => a)).coeff m) *
            MvPolynomial.X 0 ^ (m 0) := by
      conv_lhs => rw [(shiftPoly g (fun _ => a)).as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp
    have hP_eq : P = Polynomial.comp (φ (shiftPoly g (fun _ => a))) (Polynomial.X - Polynomial.C a) := by
      have h1 : g = shiftPoly (shiftPoly g (fun _ => a)) (fun _ => -a) := by
        rw [shiftPoly_shiftPoly]
        have : (fun _ : Fin 1 => a + -a) = 0 := by ext i; simp
        rw [this]
        unfold shiftPoly
        have h2 : (fun i : Fin 1 => MvPolynomial.X i + MvPolynomial.C ((0 : Fin 1 → K) i)) =
            MvPolynomial.X := by ext i; simp
        rw [h2]
        exact (MvPolynomial.aeval_X_left_apply g).symm
      have hcomp : ∀ f : MvPolynomial (Fin 1) K,
          φ (shiftPoly f (fun _ => -a)) = (φ f).comp (Polynomial.X - Polynomial.C a) := by
        intro f
        refine MvPolynomial.induction_on (motive := fun f =>
          φ (shiftPoly f (fun _ => -a)) = (φ f).comp (Polynomial.X - Polynomial.C a)) f
          (fun c => by simp [φ, shiftPoly])
          (fun p q hp hq => by rw [shiftPoly_add, map_add, map_add, Polynomial.add_comp, hp, hq])
          (fun p i hp => by
            fin_cases i
            rw [shiftPoly_mul, map_mul, map_mul, Polynomial.mul_comp, hp, shiftPoly_X, map_add]
            simp [φ, sub_eq_add_neg])
      dsimp only [P]
      conv_lhs => rw [h1]
      exact hcomp (shiftPoly g (fun _ => a))
    rw [hP_eq, hshift, map_sum, Polynomial.sum_comp]
    refine Finset.dvd_sum fun m hm => ?_
    rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_pow]
    have hφX : φ (MvPolynomial.X 0) = Polynomial.X := by simp [φ]
    rw [hφX, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hkm : k ≤ m 0 := by
      have := (le_mvPolyMult_iff hg).mp le_rfl m hm
      have heq : monomDeg m = m 0 := by
        rw [monomDeg, Finsupp.degree_apply]
        have hsub : ∑ i ∈ m.support, m i = ∑ i : Fin 1, m i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
            simpa [Finsupp.mem_support_iff] using hi)
        rw [hsub]; simp
      omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hkm) _
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hp0 : p 0 = 0
    · left; ext i; fin_cases i; exact hp0
    · right; ext i; fin_cases i; exact zmod2_eq_one_of_ne_zero hp0
  have hne01 : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ : Fin 1 => (1 : ZMod 2)) := by
    intro h; have := congrFun h 0; exact zero_ne_one this
  rw [huniv, Finset.sum_pair hne01]
  have h01K : (0 : K) ≠ 1 := zero_ne_one
  have hroots : P.rootMultiplicity 0 + P.rootMultiplicity 1 ≤ P.natDegree := by
    rw [← Polynomial.count_roots, ← Polynomial.count_roots]
    have hsub : Multiset.replicate (Multiset.count 0 P.roots) 0 +
        Multiset.replicate (Multiset.count 1 P.roots) 1 ≤ P.roots := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hx0 : x = 0
      · subst hx0; simp [h01K.symm]
      · by_cases hx1 : x = 1
        · subst hx1; simp [h01K]
        · simp [Ne.symm hx0, Ne.symm hx1]
    have hcard := Multiset.card_le_card hsub
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard
    exact hcard.trans (Polynomial.card_roots' P)
  have hc0 : (fun _ : Fin 1 => castF2 K 0) = fun _ => 0 := by ext; simp [castF2]
  have hc1 : (fun _ : Fin 1 => castF2 K 1) = fun _ => 1 := by ext; simp [castF2]
  rw [hc0, hc1]
  exact (Nat.add_le_add (hmult_le 0) (hmult_le 1)).trans (hroots.trans hP_deg)

/-- Clean non-unfolding equivalence `Option (Fin d) ≃ Fin (d + 1)` sending `none ↦ i₀` and
`some j ↦ i₀.succAbove j`. -/
noncomputable def optionFinEquiv {d : ℕ} (i₀ : Fin (d + 1)) : Option (Fin d) ≃ Fin (d + 1) :=
  Equiv.ofBijective (fun o => o.elim i₀ i₀.succAbove)
    ⟨by
      intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some j => exact absurd h.symm (Fin.succAbove_ne i₀ j)
      | some j₁ =>
        cases o₂ with
        | none => exact absurd h (Fin.succAbove_ne i₀ j₁)
        | some j₂ => exact congrArg some (Fin.succAbove_right_injective h),
     by
      intro i
      by_cases hi : i = i₀
      · exact ⟨none, hi.symm⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact ⟨some j, rfl⟩⟩

lemma optionFinEquiv_none {d : ℕ} (i₀ : Fin (d + 1)) :
    optionFinEquiv i₀ none = i₀ := rfl

lemma optionFinEquiv_some {d : ℕ} (i₀ : Fin (d + 1)) (j : Fin d) :
    optionFinEquiv i₀ (some j) = i₀.succAbove j := rfl

set_option maxHeartbeats 400000 in
/-- **Theorem 2(a), Eq. (6) — Binary Multiplicity Schwarz--Zippel Lemma:**
For every field `K` of characteristic `2`, every `d ≥ 1`, and every nonzero polynomial
`g ∈ K[x_1, ..., x_d]` of total degree `≤ D`,
`∑_{p ∈ 𝔽₂^d} mult_p(g) ≤ 2^{d-1} D`. -/
theorem binary_msz : ∀ {d D : ℕ}, 1 ≤ d → ∀ (g : MvPolynomial (Fin d) K),
    g ≠ 0 → g.totalDegree ≤ D →
    ∑ p : Fin d → ZMod 2, mvPolyMult g (fun i => castF2 K (p i)) ≤ 2 ^ (d - 1) * D := by
  intro d
  induction d with
  | zero => intro _ hd; omega
  | succ d ih_d =>
    cases d with
    | zero =>
      intro D _ g hg hD
      simpa using binary_msz_one (K := K) g hg hD
    | succ d' =>
      set d := d' + 1
      have hd1 : 1 ≤ d := Nat.succ_pos d'
      intro D _
      induction D using Nat.strong_induction_on with
      | _ D ih_D =>
        intro g hg hD
        classical
        by_cases hdiv : ∃ (v : Fin (d + 1) → ZMod 2) (c : ZMod 2), v ≠ 0 ∧ hypForm (K := K) v c ∣ g
        · obtain ⟨v, c, hv, g', hg_eq⟩ := hdiv
          have hL_ne : hypForm (K := K) v c ≠ 0 := hypForm_ne_zero hv c
          have hg'_ne : g' ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hg_eq; exact hg hg_eq
          have hdeg_eq : g.totalDegree = 1 + g'.totalDegree := by
            rw [hg_eq, totalDegree_mul_eq hL_ne hg'_ne, totalDegree_hypForm hv c]
          have hD_pos : 1 ≤ D := by omega
          have hg'_deg : g'.totalDegree ≤ D - 1 := by omega
          have hih := ih_D (D - 1) (by omega) g' hg'_ne hg'_deg
          obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
          have hvi0 : v i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
          have hH_card : (Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c)).card = 2 ^ d := by
            let e : (Fin d → ZMod 2) ≃ {p : Fin (d + 1) → ZMod 2 // ∑ i, v i * p i = c} :=
              { toFun := fun q =>
                  ⟨Fin.insertNth i₀ (c + ∑ j : Fin d, v (i₀.succAbove j) * q j) q, by
                    rw [Fin.sum_univ_succAbove _ i₀]
                    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hvi0, one_mul]
                    rw [add_assoc, zmod2_add_self, add_zero]⟩
                invFun := fun p j => p.1 (i₀.succAbove j)
                left_inv := fun q => by ext j; simp
                right_inv := fun p => by
                  ext i
                  by_cases hi : i = i₀
                  · rw [hi]
                    simp only [Fin.insertNth_apply_same]
                    have hp := p.2
                    rw [Fin.sum_univ_succAbove _ i₀, hvi0, one_mul] at hp
                    calc c + ∑ x : Fin d, v (i₀.succAbove x) * p.1 (i₀.succAbove x)
                        = (p.1 i₀ + ∑ x : Fin d, v (i₀.succAbove x) * p.1 (i₀.succAbove x)) +
                            ∑ x : Fin d, v (i₀.succAbove x) * p.1 (i₀.succAbove x) :=
                          congrArg (· + ∑ x : Fin d, v (i₀.succAbove x) * p.1 (i₀.succAbove x)) hp.symm
                      _ = p.1 i₀ := by rw [add_assoc, zmod2_add_self, add_zero]
                  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                    simp }
            rw [← Fintype.card_coe]
            have := Fintype.card_congr e.symm
            simpa [Fintype.card_pi, ZMod.card] using this
          have hsum_split : ∑ p : Fin (d + 1) → ZMod 2, mvPolyMult g (fun i => castF2 K (p i)) =
              (∑ p : Fin (d + 1) → ZMod 2, mvPolyMult (hypForm (K := K) v c) (fun i => castF2 K (p i))) +
              ∑ p : Fin (d + 1) → ZMod 2, mvPolyMult g' (fun i => castF2 K (p i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hg_eq, mvPolyMult_mul hL_ne hg'_ne]
          have hsum_L : (∑ p : Fin (d + 1) → ZMod 2,
              mvPolyMult (hypForm (K := K) v c) (fun i => castF2 K (p i))) = 2 ^ d := by
            simp_rw [mvPolyMult_hypForm hv c]
            simp [hH_card]
          rw [hsum_split, hsum_L]
          have hpow : 2 ^ d + 2 ^ d * (D - 1) = 2 ^ d * D := by
            have : D = 1 + (D - 1) := by omega
            conv_rhs => rw [this, Nat.mul_add, mul_one]
          have hih' : ∑ p : Fin (d + 1) → ZMod 2, mvPolyMult g' (fun i => castF2 K (p i)) ≤ 2 ^ d * (D - 1) := by
            simpa using hih
          simp only [Nat.add_sub_cancel]
          omega
        · push Not at hdiv
          have hhyp_bound : ∀ (v : Fin (d + 1) → ZMod 2) (c : ZMod 2), v ≠ 0 →
              ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                mvPolyMult g (fun i => castF2 K (p i)) ≤ 2 ^ (d - 1) * D := by
            intro v c hv
            obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
            have hvi0 : v i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
            let aPoly : MvPolynomial (Fin d) K :=
              MvPolynomial.C (castF2 K c) +
                ∑ j : Fin d, MvPolynomial.C (castF2 K (v (i₀.succAbove j))) * MvPolynomial.X j
            let resMap : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K :=
              MvPolynomial.aeval (Fin.insertNth i₀ aPoly (fun j => MvPolynomial.X j))
            set gH : MvPolynomial (Fin d) K := resMap g
            -- 1. gH ≠ 0
            have hgH_ne : gH ≠ 0 := by
              intro h0
              let eIdx : Fin (d + 1) ≃ Option (Fin d) := (optionFinEquiv i₀).symm
              have he_i0 : eIdx i₀ = none := (optionFinEquiv i₀).symm_apply_apply none
              have he_succ : ∀ j : Fin d, eIdx (i₀.succAbove j) = some j := fun j =>
                (optionFinEquiv i₀).symm_apply_apply (some j)
              let Φ : MvPolynomial (Fin (d + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin d) K) :=
                (MvPolynomial.renameEquiv K eIdx).trans (MvPolynomial.optionEquivLeft K (Fin d))
              have hΦ_X_i0 : Φ (MvPolynomial.X i₀) = Polynomial.X := by
                change MvPolynomial.optionEquivLeft K (Fin d) (MvPolynomial.renameEquiv K eIdx (MvPolynomial.X i₀)) =
                  Polynomial.X
                rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, he_i0,
                  MvPolynomial.optionEquivLeft_X_none]
              have hΦ_X_succ : ∀ j : Fin d, Φ (MvPolynomial.X (i₀.succAbove j)) = Polynomial.C (MvPolynomial.X j) := by
                intro j
                change MvPolynomial.optionEquivLeft K (Fin d)
                  (MvPolynomial.renameEquiv K eIdx (MvPolynomial.X (i₀.succAbove j))) =
                  Polynomial.C (MvPolynomial.X j)
                rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, he_succ j,
                  MvPolynomial.optionEquivLeft_X_some]
              have hΦ_C : ∀ r : K, Φ (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
                change MvPolynomial.optionEquivLeft K (Fin d) (MvPolynomial.renameEquiv K eIdx (MvPolynomial.C r)) =
                  Polynomial.C (MvPolynomial.C r)
                rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
              have hΦ_eval : ∀ f : MvPolynomial (Fin (d + 1)) K,
                  Polynomial.eval aPoly (Φ f) = resMap f := by
                have heq : (Polynomial.evalRingHom aPoly).comp Φ.toRingHom = resMap.toRingHom := by
                  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
                  · change Polynomial.eval aPoly (Φ (MvPolynomial.C r)) = resMap (MvPolynomial.C r)
                    rw [hΦ_C, Polynomial.eval_C]
                    change MvPolynomial.C r = MvPolynomial.aeval _ (MvPolynomial.C r)
                    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                  · change Polynomial.eval aPoly (Φ (MvPolynomial.X i)) = resMap (MvPolynomial.X i)
                    by_cases hi : i = i₀
                    · rw [hi, hΦ_X_i0, Polynomial.eval_X]
                      change aPoly = MvPolynomial.aeval _ (MvPolynomial.X i₀)
                      rw [MvPolynomial.aeval_X, Fin.insertNth_apply_same]
                    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                      rw [hΦ_X_succ j, Polynomial.eval_C]
                      change MvPolynomial.X j = MvPolynomial.aeval _ (MvPolynomial.X (i₀.succAbove j))
                      rw [MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove]
                intro f
                exact RingHom.congr_fun heq f
              have hroot : Polynomial.IsRoot (Φ g) aPoly := by
                rw [Polynomial.IsRoot, hΦ_eval]; exact h0
              obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
              have hΦ_L : Φ (hypForm (K := K) v c) = Polynomial.X - Polynomial.C aPoly := by
                rw [show hypForm (K := K) v c =
                    MvPolynomial.X i₀ +
                      (∑ j : Fin d, MvPolynomial.C (castF2 K (v (i₀.succAbove j))) *
                        MvPolynomial.X (i₀.succAbove j)) + MvPolynomial.C (castF2 K c) by
                  unfold hypForm
                  rw [Fin.sum_univ_succAbove _ i₀, hvi0, map_one, MvPolynomial.C_1, one_mul]]
                simp only [map_add, map_sum, map_mul, hΦ_X_i0, hΦ_X_succ, hΦ_C]
                rw [sub_eq_add_neg]
                have hneg : -(Polynomial.C aPoly) = Polynomial.C aPoly := by
                  rw [← map_neg]
                  congr 1
                  ext m
                  change -(aPoly.coeff m) = aPoly.coeff m
                  exact castF2_neg _
                rw [hneg]
                dsimp only [aPoly]
                rw [map_add, map_sum]
                have hCmul : ∀ j : Fin d,
                    Polynomial.C (MvPolynomial.C (castF2 K (v (i₀.succAbove j))) * MvPolynomial.X j) =
                    Polynomial.C (MvPolynomial.C (castF2 K (v (i₀.succAbove j)))) * Polynomial.C (MvPolynomial.X j) :=
                  fun j => map_mul _ _ _
                simp_rw [hCmul]
                abel
              apply hdiv v c hv
              refine ⟨Φ.symm q, ?_⟩
              apply Φ.injective
              rw [map_mul, hΦ_L, Φ.apply_symm_apply, hq]
            -- 2. gH.totalDegree ≤ D
            have hgH_deg : gH.totalDegree ≤ D := by
              refine le_trans ?_ hD
              have h1 : gH = ∑ s ∈ g.support, resMap (MvPolynomial.monomial s (g.coeff s)) := by
                dsimp only [gH]; conv_lhs => rw [g.as_sum]; exact map_sum _ _ _
              rw [h1]
              refine (totalDegree_finset_sum_le _ _).trans ?_
              rw [Finset.sup_le_iff]
              intro s hs
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
                map_finsuppProd]
              calc (MvPolynomial.C (g.coeff s) *
                      s.prod (fun i n => resMap (MvPolynomial.X i ^ n))).totalDegree
                  ≤ (MvPolynomial.C (g.coeff s)).totalDegree +
                      (s.prod (fun i n => resMap (MvPolynomial.X i ^ n))).totalDegree :=
                    MvPolynomial.totalDegree_mul _ _
                _ ≤ 0 + s.sum (fun i n => (resMap (MvPolynomial.X i ^ n)).totalDegree) := by
                    gcongr
                    · simp
                    · exact totalDegree_finset_prod_le _ _
                _ ≤ s.sum (fun i n => n) := by
                    rw [zero_add]
                    refine Finset.sum_le_sum fun i _ => ?_
                    dsimp only
                    rw [map_pow]
                    calc ((resMap (MvPolynomial.X i)) ^ s i).totalDegree
                        ≤ s i * (resMap (MvPolynomial.X i)).totalDegree :=
                          MvPolynomial.totalDegree_pow _ _
                      _ ≤ s i * 1 := by
                          gcongr
                          by_cases hi : i = i₀
                          · rw [hi]
                            simp only [resMap, MvPolynomial.aeval_X, Fin.insertNth_apply_same, aPoly]
                            refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
                            refine (totalDegree_finset_sum_le _ _).trans ?_
                            rw [Finset.sup_le_iff]
                            intro j _
                            exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
                          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                            simp [resMap]
                      _ = s i := mul_one _
                _ ≤ g.totalDegree := MvPolynomial.le_totalDegree hs
            -- 3. Multiplicity bound on H
            have hmult_res : ∀ (p : Fin (d + 1) → ZMod 2), (∑ i, v i * p i = c) →
                mvPolyMult g (fun i => castF2 K (p i)) ≤
                  mvPolyMult gH (fun j => castF2 K (p (i₀.succAbove j))) := by
              intro p hp
              set q : Fin d → ZMod 2 := fun j => p (i₀.succAbove j)
              rw [le_mvPolyMult_iff hgH_ne]
              let linPart : MvPolynomial (Fin d) K :=
                ∑ j : Fin d, MvPolynomial.C (castF2 K (v (i₀.succAbove j))) * MvPolynomial.X j
              let homMap : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K :=
                MvPolynomial.aeval (Fin.insertNth i₀ linPart (fun j => MvPolynomial.X j))
              have hshift_eq : shiftPoly gH (fun j => castF2 K (q j)) =
                  homMap (shiftPoly g (fun i => castF2 K (p i))) := by
                have hpi0 : castF2 K (p i₀) =
                    castF2 K c + ∑ j : Fin d, castF2 K (v (i₀.succAbove j)) * castF2 K (q j) := by
                  rw [Fin.sum_univ_succAbove _ i₀, hvi0, one_mul] at hp
                  have hpeq : p i₀ = c + ∑ j : Fin d, v (i₀.succAbove j) * q j := by
                    rw [← hp, add_assoc, zmod2_add_self, add_zero]
                  rw [hpeq, map_add, map_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => map_mul _ _ _
                unfold gH shiftPoly resMap homMap
                rw [aeval_comp_aeval, aeval_comp_aeval]
                congr 1
                ext i
                by_cases hi : i = i₀
                · rw [hi]
                  simp only [Fin.insertNth_apply_same, aPoly, linPart,
                    map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
                    MvPolynomial.algebraMap_eq, hpi0]
                  simp only [mul_add, Finset.sum_add_distrib, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
                  abel
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                  simp [q]
              intro m hm
              rw [hshift_eq] at hm
              set f := shiftPoly g (fun i => castF2 K (p i))
              have hf_sum : homMap f = ∑ s ∈ f.support,
                  MvPolynomial.C (f.coeff s) *
                    s.prod (fun i n => (homMap (MvPolynomial.X i)) ^ n) := by
                have h1 : homMap f = ∑ s ∈ f.support, homMap (MvPolynomial.monomial s (f.coeff s)) := by
                  conv_lhs => rw [f.as_sum]; exact map_sum _ _ _
                rw [h1]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
                map_finsuppProd]
                congr 1
                refine Finset.prod_congr rfl fun i _ => map_pow _ _ _
              rw [hf_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
              obtain ⟨s, hs, hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
              have hprod_ne : m ∈ (s.prod (fun i n => (homMap (MvPolynomial.X i)) ^ n)).support := by
                rw [MvPolynomial.mem_support_iff]
                intro h0; apply hsm; rw [MvPolynomial.coeff_C_mul, h0, mul_zero]
              have hhom1 : ∀ i : Fin (d + 1), MvPolynomial.IsHomogeneous (homMap (MvPolynomial.X i)) 1 := by
                intro i
                by_cases hi : i = i₀
                · rw [hi]
                  simp only [homMap, MvPolynomial.aeval_X, Fin.insertNth_apply_same, linPart]
                  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
                  simpa using (MvPolynomial.isHomogeneous_C (Fin d) (castF2 K (v (i₀.succAbove j)))).mul
                    (MvPolynomial.isHomogeneous_X K j)
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                  simp only [homMap, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove]
                  exact MvPolynomial.isHomogeneous_X K j
              have hhom_prod : MvPolynomial.IsHomogeneous
                  (s.prod (fun i n => (homMap (MvPolynomial.X i)) ^ n)) (monomDeg s) := by
                unfold Finsupp.prod monomDeg Finsupp.degree
                exact MvPolynomial.IsHomogeneous.prod s.support (fun i => (homMap (MvPolynomial.X i)) ^ s i)
                  (fun i => s i) (fun i _ => by simpa using (hhom1 i).pow (s i))
              have hmeq : monomDeg m = monomDeg s := by
                have hw := hhom_prod (MvPolynomial.mem_support_iff.mp hprod_ne)
                rw [monomDeg, Finsupp.degree_eq_weight_one]
                exact hw
              rw [hmeq]
              exact mvPolyMult_le_of_mem_support hs
            -- 4. Biject H with Fin d → ZMod 2 and apply ih_d!
            have hsum_le : ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                mvPolyMult g (fun i => castF2 K (p i)) ≤
                ∑ q : Fin d → ZMod 2, mvPolyMult gH (fun j => castF2 K (q j)) := by
              let eH : (Fin d → ZMod 2) → (Fin (d + 1) → ZMod 2) :=
                fun q => Fin.insertNth i₀ (c + ∑ j : Fin d, v (i₀.succAbove j) * q j) q
              have hcard_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                  mvPolyMult g (fun i => castF2 K (p i)) =
                  ∑ q : Fin d → ZMod 2, mvPolyMult g (fun i => castF2 K (eH q i)) := by
                symm
                refine Finset.sum_bij (fun q _ => eH q) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro q _
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eH]
                  rw [Fin.sum_univ_succAbove _ i₀]
                  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hvi0, one_mul]
                  rw [add_assoc, zmod2_add_self, add_zero]
                · intro q₁ _ q₂ _ h
                  ext j
                  have := congrFun h (i₀.succAbove j)
                  simpa [eH] using this
                · intro p hp
                  have hp' : ∑ i, v i * p i = c := (Finset.mem_filter.mp hp).2
                  refine ⟨fun j => p (i₀.succAbove j), Finset.mem_univ _, ?_⟩
                  ext i
                  by_cases hi : i = i₀
                  · rw [hi]
                    simp only [eH, Fin.insertNth_apply_same]
                    rw [Fin.sum_univ_succAbove _ i₀, hvi0, one_mul] at hp'
                    rw [← hp', add_assoc, zmod2_add_self, add_zero]
                  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                    simp [eH]
              rw [hcard_eq]
              refine Finset.sum_le_sum fun q _ => ?_
              have heHq : ∑ i, v i * eH q i = c := by
                rw [Fin.sum_univ_succAbove _ i₀]
                simp only [eH, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hvi0, one_mul]
                rw [add_assoc, zmod2_add_self, add_zero]
              have hqeq : (fun j => castF2 K (eH q (i₀.succAbove j))) = (fun j => castF2 K (q j)) := by
                ext j; simp [eH]
              rw [← hqeq]
              exact hmult_res (eH q) heHq
            exact hsum_le.trans (ih_d hd1 gH hgH_ne hgH_deg)
          -- Double-count over all nonzero v and c : ZMod 2.
          set Vnz : Finset (Fin (d + 1) → ZMod 2) := Finset.univ.filter (fun v => v ≠ 0)
          have hVnz_card : Vnz.card = 2 ^ (d + 1) - 1 := by
            have htot : (Finset.univ : Finset (Fin (d + 1) → ZMod 2)).card = 2 ^ (d + 1) := by
              simp [Fintype.card_pi, ZMod.card]
            have h0 : Vnz = Finset.univ.erase 0 := by ext v; simp [Vnz]
            rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), htot]
          have hdouble : ∑ v ∈ Vnz, ∑ c : ZMod 2,
              ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                mvPolyMult g (fun i => castF2 K (p i)) =
              Vnz.card * ∑ p : Fin (d + 1) → ZMod 2, mvPolyMult g (fun i => castF2 K (p i)) := by
            have hinner : ∀ v ∈ Vnz, ∑ c : ZMod 2,
                ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                  mvPolyMult g (fun i => castF2 K (p i)) =
                ∑ p : Fin (d + 1) → ZMod 2, mvPolyMult g (fun i => castF2 K (p i)) := by
              intro v _
              exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i)
                (fun _ _ => Finset.mem_univ _) _
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
          have hupper : ∑ v ∈ Vnz, ∑ c : ZMod 2,
              ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) → ZMod 2 => ∑ i, v i * p i = c),
                mvPolyMult g (fun i => castF2 K (p i)) ≤
              Vnz.card * (2 * (2 ^ (d - 1) * D)) := by
            calc _ ≤ ∑ _v ∈ Vnz, ∑ _c : ZMod 2, (2 ^ (d - 1) * D) := by
                  refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun c _ =>
                    hhyp_bound v c (Finset.mem_filter.mp hv).2
              _ = Vnz.card * (2 * (2 ^ (d - 1) * D)) := by
                  simp [Finset.sum_const, ZMod.card, smul_eq_mul]
          rw [hdouble] at hupper
          have hVnz_pos : 0 < Vnz.card := by
            rw [hVnz_card]
            have : 1 < 2 ^ (d + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)
            omega
          have hres := Nat.le_of_mul_le_mul_left hupper hVnz_pos
          have hpow2 : 2 * (2 ^ (d - 1) * D) = 2 ^ d * D := by
            rw [← mul_assoc]
            have : 2 * 2 ^ (d - 1) = 2 ^ d := by
              conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
            rw [this]
          simpa [Nat.add_sub_cancel, hpow2] using hres

end BinaryMSZ

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
