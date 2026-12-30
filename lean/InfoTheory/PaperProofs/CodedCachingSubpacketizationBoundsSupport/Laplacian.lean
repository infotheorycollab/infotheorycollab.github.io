import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Continuous-Time Graph Laplacian, Heat Kernel Semigroup, and Entropy Derivative

Formalizes the finite-graph Laplacian `L`, uniform inner product `⟪·, ·⟫`,
Dirichlet form `ℰ`, continuous-time transition semigroup `P_t = e^{-tL}`,
positivity on connected components, conditional entropy `H(t)` with its
exact derivative formula (eq. `eq:Hprime`), and the symmetrized log-sum inequality.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators Matrix

section GraphLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree in a finite simple graph `G`. -/
def graphDeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj v u).card

/-- Unnormalized graph Laplacian `L` acting on `V → ℝ`. -/
def laplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun v u =>
    if v = u then (graphDeg G v : ℝ)
    else if G.Adj v u then -1
    else 0

lemma laplacian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    laplacian G v v = (graphDeg G v : ℝ) := by
  simp [laplacian]

lemma laplacian_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (h : v ≠ u) :
    laplacian G v u = if G.Adj v u then -1 else 0 := by
  simp [laplacian, h]

lemma laplacian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacian G).IsHermitian := by
  ext v u
  simp only [Matrix.conjTranspose_apply, star_trivial, laplacian, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm]
    · have hadj' : ¬ G.Adj v u := fun hba => hadj hba.symm
      simp [hadj, hadj']

lemma laplacian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (v : V) :
    (laplacian G *ᵥ f) v = ∑ u : V, if G.Adj v u then f v - f u else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∑ u : V, laplacian G v u * f u =
      (graphDeg G v : ℝ) * f v + ∑ u : V, if G.Adj v u then -f u else 0 := by
    have hsplit : ∀ u : V, laplacian G v u * f u =
        (if u = v then (graphDeg G v : ℝ) * f v else 0) +
        (if G.Adj v u then -f u else 0) := by
      intro u
      by_cases huv : u = v
      · subst huv
        simp [laplacian, G.loopless.irrefl]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [laplacian, Matrix.of_apply, hvu, huv, ite_false, zero_add]
        split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [h1]
  have hdeg : (graphDeg G v : ℝ) * f v = ∑ u : V, if G.Adj v u then f v else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hdeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

lemma laplacian_mulVec_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    laplacian G *ᵥ (fun _ => c) = 0 := by
  ext v
  simp [laplacian_mulVec]

/-- Uniform inner product `⟪f, g⟫ = (1 / |V|) ∑_v f(v) g(v)`. -/
noncomputable def uInner (f g : V → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, f v * g v

lemma uInner_comm (f g : V → ℝ) : uInner f g = uInner g f := by
  unfold uInner
  congr 1
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

lemma uInner_add_left (f₁ f₂ g : V → ℝ) : uInner (f₁ + f₂) g = uInner f₁ g + uInner f₂ g := by
  unfold uInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma uInner_add_right (f g₁ g₂ : V → ℝ) : uInner f (g₁ + g₂) = uInner f g₁ + uInner f g₂ := by
  rw [uInner_comm, uInner_add_left, uInner_comm g₁, uInner_comm g₂]

lemma uInner_sub_left (f₁ f₂ g : V → ℝ) : uInner (f₁ - f₂) g = uInner f₁ g - uInner f₂ g := by
  unfold uInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma uInner_smul_left (c : ℝ) (f g : V → ℝ) : uInner (c • f) g = c * uInner f g := by
  unfold uInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma uInner_self_nonneg (f : V → ℝ) : 0 ≤ uInner f f := by
  unfold uInner
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => mul_self_nonneg (f v))

lemma uInner_cauchy_schwarz (f g : V → ℝ) :
    (uInner f g) ^ 2 ≤ uInner f f * uInner g g := by
  unfold uInner
  have hcs : (∑ v : V, f v * g v) ^ 2 ≤ (∑ v : V, f v * f v) * (∑ v : V, g v * g v) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) f g
    simpa [sq] using this
  have hinv : 0 ≤ (1 / (Fintype.card V : ℝ)) ^ 2 := sq_nonneg _
  calc ((1 / (Fintype.card V : ℝ)) * ∑ v : V, f v * g v) ^ 2
      = (1 / (Fintype.card V : ℝ)) ^ 2 * (∑ v : V, f v * g v) ^ 2 := by ring
    _ ≤ (1 / (Fintype.card V : ℝ)) ^ 2 * ((∑ v : V, f v * f v) * (∑ v : V, g v * g v)) :=
        mul_le_mul_of_nonneg_left hcs hinv
    _ = ((1 / (Fintype.card V : ℝ)) * ∑ v : V, f v * f v) *
        ((1 / (Fintype.card V : ℝ)) * ∑ v : V, g v * g v) := by ring

/-- Dirichlet form `ℰ(f) = ⟪f, L f⟫`. -/
noncomputable def dirichlet (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  uInner f (laplacian G *ᵥ f)

lemma sum_mul_laplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℝ) :
    ∑ v : V, f v * (laplacian G *ᵥ g) v =
      (1 / 2) * ∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (g v - g u) else 0 := by
  have h1 : ∑ v : V, f v * (laplacian G *ᵥ g) v =
      ∑ v : V, ∑ u : V, if G.Adj v u then f v * (g v - g u) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [laplacian_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have h2 : ∑ v : V, ∑ u : V, (if G.Adj v u then f v * (g v - g u) else 0) =
      ∑ v : V, ∑ u : V, (if G.Adj v u then (-f u) * (g v - g u) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · simp only [hadj, hadj.symm, ite_true]; ring
    · have hadj' : ¬ G.Adj u v := fun h => hadj h.symm
      simp [hadj, hadj']
  have h3 : 2 * (∑ v : V, f v * (laplacian G *ᵥ g) v) =
      ∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (g v - g u) else 0 := by
    calc 2 * (∑ v : V, f v * (laplacian G *ᵥ g) v)
        = (∑ v : V, ∑ u : V, if G.Adj v u then f v * (g v - g u) else 0) +
          (∑ v : V, ∑ u : V, if G.Adj v u then (-f u) * (g v - g u) else 0) := by
            rw [h1, ← h2]; ring
      _ = ∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (g v - g u) else 0 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> ring
  linarith

lemma dirichlet_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    dirichlet G f = (1 / (2 * (Fintype.card V : ℝ))) *
      ∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) ^ 2 else 0 := by
  unfold dirichlet uInner
  rw [sum_mul_laplacian_eq]
  have : ∑ v : V, ∑ u : V, (if G.Adj v u then (f v - f u) * (f v - f u) else 0) =
      ∑ v : V, ∑ u : V, (if G.Adj v u then (f v - f u) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [this]
  ring

lemma dirichlet_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    0 ≤ dirichlet G f := by
  rw [dirichlet_eq_half_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma dirichlet_cauchy_schwarz (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℝ) :
    (uInner f (laplacian G *ᵥ g)) ^ 2 ≤ dirichlet G f * dirichlet G g := by
  -- Use bilinearity of (f, g) ↦ ⟪f, L g⟫ and PSD-ness
  by_cases hgg : dirichlet G g = 0
  · have hzero : uInner f (laplacian G *ᵥ g) = 0 := by
      -- For all t, 0 ≤ dirichlet G (f + t • g) = dirichlet G f + 2 t ⟪f, Lg⟫ + t^2 dirichlet G g
      have hquad : ∀ t : ℝ, 0 ≤ dirichlet G f + 2 * t * uInner f (laplacian G *ᵥ g) := by
        intro t
        have hnn := dirichlet_nonneg G (f + t • g)
        have hexp : dirichlet G (f + t • g) =
            dirichlet G f + 2 * t * uInner f (laplacian G *ᵥ g) + t ^ 2 * dirichlet G g := by
          unfold dirichlet uInner
          rw [sum_mul_laplacian_eq, sum_mul_laplacian_eq, sum_mul_laplacian_eq, sum_mul_laplacian_eq]
          have hsum : ∑ v : V, ∑ u : V, (if G.Adj v u then ((f + t • g) v - (f + t • g) u) * ((f + t • g) v - (f + t • g) u) else 0) =
              (∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (f v - f u) else 0) +
              2 * t * (∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (g v - g u) else 0) +
              t ^ 2 * (∑ v : V, ∑ u : V, if G.Adj v u then (g v - g u) * (g v - g u) else 0) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> simp [Pi.add_apply, Pi.smul_apply] <;> ring
          rw [hsum]; ring
        rw [hexp, hgg, mul_zero, add_zero] at hnn
        exact hnn
      by_contra hne
      have := hquad (-(dirichlet G f + 1) / (2 * uInner f (laplacian G *ᵥ g)))
      have hcancel : 2 * (-(dirichlet G f + 1) / (2 * uInner f (laplacian G *ᵥ g))) *
          uInner f (laplacian G *ᵥ g) = -(dirichlet G f + 1) := by
        field_simp [hne]
      linarith
    rw [hzero, hgg]; simp
  · have hgg_pos : 0 < dirichlet G g := lt_of_le_of_ne (dirichlet_nonneg G g) (Ne.symm hgg)
    let t := -uInner f (laplacian G *ᵥ g) / dirichlet G g
    have hnn := dirichlet_nonneg G (f + t • g)
    have hexp : dirichlet G (f + t • g) =
        dirichlet G f + 2 * t * uInner f (laplacian G *ᵥ g) + t ^ 2 * dirichlet G g := by
      unfold dirichlet uInner
      rw [sum_mul_laplacian_eq, sum_mul_laplacian_eq, sum_mul_laplacian_eq, sum_mul_laplacian_eq]
      have hsum : ∑ v : V, ∑ u : V, (if G.Adj v u then ((f + t • g) v - (f + t • g) u) * ((f + t • g) v - (f + t • g) u) else 0) =
          (∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (f v - f u) else 0) +
          2 * t * (∑ v : V, ∑ u : V, if G.Adj v u then (f v - f u) * (g v - g u) else 0) +
          t ^ 2 * (∑ v : V, ∑ u : V, if G.Adj v u then (g v - g u) * (g v - g u) else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp [Pi.add_apply, Pi.smul_apply] <;> ring
      rw [hsum]; ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (dirichlet G f + 2 * t * uInner f (laplacian G *ᵥ g) + t ^ 2 * dirichlet G g) *
        dirichlet G g := mul_nonneg hnn hgg_pos.le
    have hsimp : (dirichlet G f + 2 * t * uInner f (laplacian G *ᵥ g) + t ^ 2 * dirichlet G g) *
        dirichlet G g = dirichlet G f * dirichlet G g - (uInner f (laplacian G *ᵥ g)) ^ 2 := by
      dsimp [t]
      field_simp [hgg_pos.ne']
      ring
    linarith

lemma dirichlet_bipartite {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {K : ℕ} (H : BipartiteInducedMatchingGraph X Y K) [DecidableRel H.toSimpleGraph.Adj]
    (f : X ⊕ Y → ℝ) :
    dirichlet H.toSimpleGraph f =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ e ∈ H.edgeSet, (f (Sum.inl e.1) - f (Sum.inr e.2)) ^ 2 := by
  rw [dirichlet_eq_half_sum]
  have hsum : ∑ v : X ⊕ Y, ∑ u : X ⊕ Y, (if H.toSimpleGraph.Adj v u then (f v - f u) ^ 2 else 0) =
      2 * ∑ e ∈ H.edgeSet, (f (Sum.inl e.1) - f (Sum.inr e.2)) ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hll : ∑ x : X, ∑ x' : X, (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inl x') then (f (Sum.inl x) - f (Sum.inl x')) ^ 2 else 0) = 0 := by
      simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    have hrr : ∑ y : Y, ∑ y' : Y, (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inr y') then (f (Sum.inr y) - f (Sum.inr y')) ^ 2 else 0) = 0 := by
      simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    have hAdj_lr : ∀ x y, H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) ↔ (x, y) ∈ H.edgeSet :=
      fun _ _ => Iff.rfl
    have hAdj_rl : ∀ y x, H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) ↔ (x, y) ∈ H.edgeSet :=
      fun _ _ => Iff.rfl
    have hlr : ∑ x : X, ∑ y : Y, (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) then (f (Sum.inl x) - f (Sum.inr y)) ^ 2 else 0) =
        ∑ e ∈ H.edgeSet, (f (Sum.inl e.1) - f (Sum.inr e.2)) ^ 2 := by
      simp_rw [hAdj_lr]
      rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
    have hrl : ∑ y : Y, ∑ x : X, (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) then (f (Sum.inr y) - f (Sum.inl x)) ^ 2 else 0) =
        ∑ e ∈ H.edgeSet, (f (Sum.inl e.1) - f (Sum.inr e.2)) ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ x : X, ∀ y : Y,
          (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) then (f (Sum.inr y) - f (Sum.inl x)) ^ 2 else 0) =
          (if (x, y) ∈ H.edgeSet then (f (Sum.inl x) - f (Sum.inr y)) ^ 2 else 0) := by
        intro x y
        rw [if_congr (hAdj_rl y x) rfl rfl]
        split_ifs <;> ring
      simp_rw [this]
      rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hll, hrr, hlr, hrl]
    ring
  rw [hsum]
  ring

/-! ## Spectral Decomposition and Heat Kernel `P_t = e^{-tL}` -/

/-- Eigenvalues of the graph Laplacian `L`. -/
noncomputable def lapEigenval (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (laplacian_isHermitian G).eigenvalues ∘ (Fintype.equivFin V).symm

/-- Orthonormal eigenvectors of `L` in the standard Euclidean inner product on `V → ℝ`. -/
noncomputable def lapEigenvec (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) : V → ℝ :=
  ((laplacian_isHermitian G).eigenvectorBasis ((Fintype.equivFin V).symm j)).ofLp

lemma laplacian_mulVec_eigenvec (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) :
    laplacian G *ᵥ lapEigenvec G j = lapEigenval G j • lapEigenvec G j := by
  simpa [lapEigenvec, lapEigenval, RCLike.real_smul_eq_coe_smul] using
    (laplacian_isHermitian G).mulVec_eigenvectorBasis ((Fintype.equivFin V).symm j)

lemma lapEigenvec_orthonormal (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (Fintype.card V)) :
    ∑ v : V, lapEigenvec G i v * lapEigenvec G j v = if i = j then 1 else 0 := by
  have horth := (laplacian_isHermitian G).eigenvectorBasis.orthonormal
  have h := orthonormal_iff_ite.mp horth ((Fintype.equivFin V).symm i) ((Fintype.equivFin V).symm j)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial, dotProduct, EmbeddingLike.apply_eq_iff_eq] at h
  simpa [lapEigenvec, mul_comm] using h

lemma lapEigenvec_complete (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    f = ∑ j : Fin (Fintype.card V), (∑ v : V, f v * lapEigenvec G j v) • lapEigenvec G j := by
  let b := (laplacian_isHermitian G).eigenvectorBasis
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have hrepr := (b.sum_repr' x).symm
  ext v
  have hv : f v = ∑ j : V, inner ℝ (b j) x * (b j).ofLp v := by
    have h0 := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp v) hrepr
    simpa [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  rw [hv, ← (Fintype.equivFin V).symm.sum_comp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : inner ℝ (b ((Fintype.equivFin V).symm j)) x = ∑ w : V, f w * lapEigenvec G j w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, x, lapEigenvec, b]
  rw [hinner]
  rfl

lemma lapEigenval_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) : 0 ≤ lapEigenval G j := by
  have hnn := dirichlet_nonneg G (lapEigenvec G j)
  unfold dirichlet uInner at hnn
  rw [laplacian_mulVec_eigenvec] at hnn
  simp only [Pi.smul_apply, smul_eq_mul] at hnn
  have hsum : ∑ v : V, lapEigenvec G j v * (lapEigenval G j * lapEigenvec G j v) =
      lapEigenval G j := by
    have : ∑ v : V, lapEigenvec G j v * (lapEigenval G j * lapEigenvec G j v) =
        lapEigenval G j * ∑ v : V, lapEigenvec G j v * lapEigenvec G j v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [this, lapEigenvec_orthonormal G j j, if_pos rfl, mul_one]
  rw [hsum] at hnn
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by positivity
  nlinarith

/-- The continuous-time heat kernel `P_t = e^{-tL}` defined spectrally. -/
noncomputable def heatKernel (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w =>
    ∑ j : Fin (Fintype.card V),
      Real.exp (-t * lapEigenval G j) * lapEigenvec G j v * lapEigenvec G j w

lemma heatKernel_symm (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (v w : V) :
    heatKernel G t v w = heatKernel G t w v := by
  simp only [heatKernel, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma heatKernel_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    heatKernel G 0 = 1 := by
  ext v w
  have hrepr := congrFun (lapEigenvec_complete G (fun u => if u = w then 1 else 0)) v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrepr
  simp only [heatKernel, Matrix.of_apply, neg_zero, zero_mul, Real.exp_zero, one_mul,
    Matrix.one_apply]
  have hcomm : ∑ j : Fin (Fintype.card V), lapEigenvec G j v * lapEigenvec G j w =
      ∑ j : Fin (Fintype.card V), lapEigenvec G j w * lapEigenvec G j v :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm, ← hrepr]

lemma heatKernel_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (f : V → ℝ) (v : V) :
    (heatKernel G t *ᵥ f) v =
      ∑ j : Fin (Fintype.card V),
        Real.exp (-t * lapEigenval G j) * (∑ w : V, f w * lapEigenvec G j w) * lapEigenvec G j v := by
  rw [Matrix.mulVec, dotProduct]
  simp only [heatKernel, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => by ring

lemma uInner_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℝ) :
    uInner f g = (1 / (Fintype.card V : ℝ)) *
      ∑ j : Fin (Fintype.card V),
        (∑ v : V, f v * lapEigenvec G j v) * (∑ v : V, g v * lapEigenvec G j v) := by
  unfold uInner
  congr 1
  have hsum : ∑ v : V, f v * g v =
      ∑ v : V, (∑ j : Fin (Fintype.card V), (∑ w : V, f w * lapEigenvec G j w) * lapEigenvec G j v) * g v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hf : f v = ∑ j : Fin (Fintype.card V), (∑ w : V, f w * lapEigenvec G j w) * lapEigenvec G j v := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (lapEigenvec_complete G f) v
    rw [← hf]
  rw [hsum]
  have hsum2 : ∑ v : V, (∑ j : Fin (Fintype.card V), (∑ w : V, f w * lapEigenvec G j w) * lapEigenvec G j v) * g v =
      ∑ v : V, ∑ j : Fin (Fintype.card V), (∑ w : V, f w * lapEigenvec G j w) * (g v * lapEigenvec G j v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]

lemma uInner_heatKernel_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (f g : V → ℝ) :
    uInner f (heatKernel G t *ᵥ g) = (1 / (Fintype.card V : ℝ)) *
      ∑ j : Fin (Fintype.card V),
        Real.exp (-t * lapEigenval G j) *
          (∑ v : V, f v * lapEigenvec G j v) * (∑ v : V, g v * lapEigenvec G j v) := by
  unfold uInner
  congr 1
  have hsum : ∑ v : V, f v * (heatKernel G t *ᵥ g) v =
      ∑ v : V, ∑ j : Fin (Fintype.card V),
        f v * (Real.exp (-t * lapEigenval G j) * (∑ w : V, g w * lapEigenvec G j w) * lapEigenvec G j v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [heatKernel_mulVec, Finset.mul_sum]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ v : V,
      f v * (Real.exp (-t * lapEigenval G j) * (∑ w : V, g w * lapEigenvec G j w) * lapEigenvec G j v) =
      (Real.exp (-t * lapEigenval G j) * (∑ w : V, g w * lapEigenvec G j w)) * (f v * lapEigenvec G j v) :=
    fun v => by ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

lemma dirichlet_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    dirichlet G f = (1 / (Fintype.card V : ℝ)) *
      ∑ j : Fin (Fintype.card V),
        lapEigenval G j * (∑ v : V, f v * lapEigenvec G j v) ^ 2 := by
  unfold dirichlet uInner
  congr 1
  have hLf : laplacian G *ᵥ f =
      ∑ j : Fin (Fintype.card V),
        (lapEigenval G j * ∑ v : V, f v * lapEigenvec G j v) • lapEigenvec G j := by
    conv_lhs => rw [lapEigenvec_complete G f]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, laplacian_mulVec_eigenvec, smul_smul, mul_comm]
  rw [hLf]
  have hsum : ∑ v : V, f v * (∑ j : Fin (Fintype.card V),
        (lapEigenval G j * ∑ w : V, f w * lapEigenvec G j w) • lapEigenvec G j) v =
      ∑ v : V, ∑ j : Fin (Fintype.card V),
        (lapEigenval G j * ∑ w : V, f w * lapEigenvec G j w) * (f v * lapEigenvec G j v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

lemma laplacian_dotProduct_symm (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℝ) :
    ∑ v : V, (laplacian G *ᵥ f) v * g v = ∑ v : V, f v * (laplacian G *ᵥ g) v := by
  have hT : ∀ v u, laplacian G v u = laplacian G u v := fun v u => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (laplacian_isHermitian G).eq u) v
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hT v u]; ring

lemma uInner_heatKernel_laplacian_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (f : V → ℝ) :
    uInner f (heatKernel G t *ᵥ (laplacian G *ᵥ f)) = (1 / (Fintype.card V : ℝ)) *
      ∑ j : Fin (Fintype.card V),
        lapEigenval G j * Real.exp (-t * lapEigenval G j) *
          (∑ v : V, f v * lapEigenvec G j v) ^ 2 := by
  rw [uInner_heatKernel_spectral]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∑ v : V, (laplacian G *ᵥ f) v * lapEigenvec G j v =
      lapEigenval G j * ∑ v : V, f v * lapEigenvec G j v := by
    rw [laplacian_dotProduct_symm, laplacian_mulVec_eigenvec]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hinner]
  ring

lemma dirichlet_heatKernel_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 ≤ t) (f : V → ℝ) :
    dirichlet G (heatKernel G t *ᵥ f) ≤ dirichlet G f := by
  rw [dirichlet_spectral, dirichlet_spectral]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  have hcoeff : ∑ v : V, (heatKernel G t *ᵥ f) v * lapEigenvec G j v =
      Real.exp (-t * lapEigenval G j) * ∑ v : V, f v * lapEigenvec G j v := by
    have hsum : ∑ v : V, (heatKernel G t *ᵥ f) v * lapEigenvec G j v =
        ∑ v : V, ∑ i : Fin (Fintype.card V),
          Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w) *
            lapEigenvec G i v * lapEigenvec G j v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [heatKernel_mulVec, Finset.sum_mul]
    rw [hsum, Finset.sum_comm]
    have hterm : ∀ i : Fin (Fintype.card V),
        ∑ v : V, Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w) *
          lapEigenvec G i v * lapEigenvec G j v =
        if i = j then Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w) else 0 := by
      intro i
      have hfac : ∑ v : V, Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w) *
          lapEigenvec G i v * lapEigenvec G j v =
          (Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w)) *
          ∑ v : V, lapEigenvec G i v * lapEigenvec G j v := by
        have h1 : ∀ v : V,
            Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w) *
              lapEigenvec G i v * lapEigenvec G j v =
            (Real.exp (-t * lapEigenval G i) * (∑ w : V, f w * lapEigenvec G i w)) *
              (lapEigenvec G i v * lapEigenvec G j v) := fun v => by ring
        simp_rw [h1, ← Finset.mul_sum]
      rw [hfac, lapEigenvec_orthonormal]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  rw [hcoeff]
  have hlam : 0 ≤ lapEigenval G j := lapEigenval_nonneg G j
  have hexp_le : Real.exp (-t * lapEigenval G j) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_sq : (Real.exp (-t * lapEigenval G j)) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-t * lapEigenval G j)]
  calc lapEigenval G j * (Real.exp (-t * lapEigenval G j) * ∑ v : V, f v * lapEigenvec G j v) ^ 2
      = lapEigenval G j * (Real.exp (-t * lapEigenval G j)) ^ 2 *
          (∑ v : V, f v * lapEigenvec G j v) ^ 2 := by ring
    _ ≤ lapEigenval G j * 1 * (∑ v : V, f v * lapEigenvec G j v) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hexp_sq hlam
    _ = lapEigenval G j * (∑ v : V, f v * lapEigenvec G j v) ^ 2 := by ring

/-- Exact time derivative of the heat kernel: `d/dt P_t(v, w) = -(L P_t)(v, w)`. -/
lemma hasDerivAt_heatKernel (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) (t : ℝ) :
    HasDerivAt (fun s => heatKernel G s v w)
      (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) t := by
  have hderiv : HasDerivAt (fun s => heatKernel G s v w)
      (∑ j : Fin (Fintype.card V),
        (-lapEigenval G j * Real.exp (-t * lapEigenval G j)) *
          lapEigenvec G j v * lapEigenvec G j w) t := by
    unfold heatKernel
    simp only [Matrix.of_apply]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun s => -s * lapEigenval G j) (-lapEigenval G j) t := by
      have := (hasDerivAt_id t).neg.mul_const (lapEigenval G j)
      simpa using this
    have h2 : HasDerivAt (fun s => Real.exp (-s * lapEigenval G j))
        (Real.exp (-t * lapEigenval G j) * (-lapEigenval G j)) t := h1.exp
    have h3 := (h2.mul_const (lapEigenvec G j v)).mul_const (lapEigenvec G j w)
    convert h3 using 1
    ring
  convert hderiv using 1
  have hL : (laplacian G *ᵥ (fun u => heatKernel G t u w)) v =
      ∑ j : Fin (Fintype.card V),
        lapEigenval G j * Real.exp (-t * lapEigenval G j) *
          lapEigenvec G j v * lapEigenvec G j w := by
    have hfun : (fun u => heatKernel G t u w) =
        ∑ j : Fin (Fintype.card V),
          (Real.exp (-t * lapEigenval G j) * lapEigenvec G j w) • lapEigenvec G j := by
      ext u
      simp only [heatKernel, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, Matrix.mulVec_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, laplacian_mulVec_eigenvec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hL, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Row sum of `P_t` is identically 1. -/
lemma heatKernel_row_sum (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (v : V) :
    ∑ w : V, heatKernel G t v w = 1 := by
  let g : ℝ → ℝ := fun s => ∑ w : V, heatKernel G s v w
  have hg0 : g 0 = 1 := by
    dsimp [g]
    simp [heatKernel_zero, Matrix.one_apply]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt g (∑ w : V, -(laplacian G *ᵥ (fun u => heatKernel G s u w)) v) s :=
      HasDerivAt.fun_sum fun w _ => hasDerivAt_heatKernel G v w s
    convert h1 using 1
    rw [Finset.sum_neg_distrib]
    have hzero : ∑ w : V, (laplacian G *ᵥ (fun u => heatKernel G s u w)) v = 0 := by
      have hswap : ∑ w : V, (laplacian G *ᵥ (fun u => heatKernel G s u w)) v =
          (laplacian G *ᵥ (heatKernel G s *ᵥ fun _ => 1)) v := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hswap]
      have hP1 : heatKernel G s *ᵥ (fun _ : V => (1 : ℝ)) =
          ∑ j : Fin (Fintype.card V),
            (Real.exp (-s * lapEigenval G j) * ∑ w : V, lapEigenvec G j w) • lapEigenvec G j := by
        ext u
        rw [heatKernel_mulVec]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [hP1, Matrix.mulVec_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mulVec_smul, laplacian_mulVec_eigenvec]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h0 : lapEigenval G j * ∑ w : V, lapEigenvec G j w = 0 := by
        have hsym := laplacian_dotProduct_symm G (lapEigenvec G j) (fun _ => (1 : ℝ))
        rw [laplacian_mulVec_eigenvec, laplacian_mulVec_const] at hsym
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, ← Finset.mul_sum] at hsym
        exact hsym
      calc Real.exp (-s * lapEigenval G j) * (∑ w : V, lapEigenvec G j w) *
            (lapEigenval G j * lapEigenvec G j v)
          = Real.exp (-s * lapEigenval G j) * (lapEigenval G j * ∑ w : V, lapEigenvec G j w) *
              lapEigenvec G j v := by ring
        _ = 0 := by rw [h0]; ring
    linarith
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
    (fun s => (hg_deriv s).deriv) t 0
  exact hconst.trans hg0

/-! ## Nonnegativity and Strict Positivity of `P_t` via Matrix Exponential -/

/-- The shifted nonnegative matrix `A = d_max I - L` where `d_max = |V|`. -/
noncomputable def shiftedAdj (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - laplacian G

lemma shiftedAdj_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    0 ≤ shiftedAdj G v w := by
  unfold shiftedAdj
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases h : v = w
  · subst h
    rw [if_pos rfl, laplacian_apply_diag]
    have hdeg : graphDeg G v ≤ Fintype.card V := Finset.card_le_univ _
    have : (graphDeg G v : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hdeg
    linarith
  · rw [if_neg h, laplacian_apply_ne G h]
    split_ifs <;> norm_num

lemma shiftedAdj_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (h : G.Adj v w) :
    shiftedAdj G v w = 1 := by
  have hne : v ≠ w := G.ne_of_adj h
  unfold shiftedAdj
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, laplacian_apply_ne G hne, h]

lemma shiftedAdj_eq_zero_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (hne : v ≠ w) (h : ¬ G.Adj v w) : shiftedAdj G v w = 0 := by
  unfold shiftedAdj
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, laplacian_apply_ne G hne, h]

lemma shiftedAdj_pow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v w : V) :
    0 ≤ (shiftedAdj G ^ k) v w := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (shiftedAdj_nonneg G v u) (ih u)

lemma shiftedAdj_pow_pos_of_walk (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (p : G.Walk v w) : 1 ≤ (shiftedAdj G ^ p.length) v w := by
  induction p with
  | nil =>
    simp [pow_zero, Matrix.one_apply]
  | @cons a b c hadj p' ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hmem : b ∈ (Finset.univ : Finset V) := Finset.mem_univ b
    have hle : shiftedAdj G a b * (shiftedAdj G ^ p'.length) b c ≤
        ∑ u : V, shiftedAdj G a u * (shiftedAdj G ^ p'.length) u c :=
      Finset.single_le_sum (fun u _ => mul_nonneg (shiftedAdj_nonneg G a u)
        (shiftedAdj_pow_nonneg G p'.length u c)) hmem
    rw [shiftedAdj_pos_of_adj G hadj, one_mul] at hle
    exact le_trans ih hle

lemma shiftedAdj_pow_zero_of_not_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {v w : V} (h : ¬ G.Reachable v w) : (shiftedAdj G ^ k) v w = 0 := by
  induction k generalizing v with
  | zero =>
    have hne : v ≠ w := fun hEq => h (hEq ▸ SimpleGraph.Reachable.refl v)
    simp [pow_zero, Matrix.one_apply, hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hvu : v = u
    · subst hvu
      rw [ih h, mul_zero]
    · by_cases hadj : G.Adj v u
      · have hnot : ¬ G.Reachable u w := fun huw => h (hadj.reachable.trans huw)
        rw [ih hnot, mul_zero]
      · rw [shiftedAdj_eq_zero_of_not_adj G hvu hadj, zero_mul]

lemma shiftedAdj_pow_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v w : V) :
    (shiftedAdj G ^ k) v w =
      ∑ j : Fin (Fintype.card V),
        ((Fintype.card V : ℝ) - lapEigenval G j) ^ k * lapEigenvec G j v * lapEigenvec G j w := by
  have hA_eig : ∀ j : Fin (Fintype.card V),
      shiftedAdj G *ᵥ lapEigenvec G j = ((Fintype.card V : ℝ) - lapEigenval G j) • lapEigenvec G j := by
    intro j
    unfold shiftedAdj
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, laplacian_mulVec_eigenvec, sub_smul]
  induction k generalizing v with
  | zero =>
    have h0 := congrFun (congrFun (heatKernel_zero G) v) w
    simp only [heatKernel, Matrix.of_apply, neg_zero, zero_mul, Real.exp_zero, one_mul] at h0
    simpa [pow_zero] using h0.symm
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hfun : (fun u => (shiftedAdj G ^ k) u w) =
        ∑ j : Fin (Fintype.card V),
          (((Fintype.card V : ℝ) - lapEigenval G j) ^ k * lapEigenvec G j w) • lapEigenvec G j := by
      ext u; rw [ih u]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hvec : (shiftedAdj G *ᵥ (fun u => (shiftedAdj G ^ k) u w)) v =
        ∑ j : Fin (Fintype.card V),
          ((Fintype.card V : ℝ) - lapEigenval G j) ^ (k + 1) * lapEigenvec G j v * lapEigenvec G j w := by
      rw [hfun, Matrix.mulVec_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hA_eig j]
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    simpa [Matrix.mulVec, dotProduct] using hvec

/-- The spectral heat kernel equals the power-series matrix exponential
`e^{-t |V|} • ∑_k (t^k / k!) (|V| I - L)^k`. -/
lemma heatKernel_eq_shifted_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (v w : V) :
    heatKernel G t v w =
      Real.exp (-t * (Fintype.card V : ℝ)) *
        ∑' k : ℕ, (t ^ k / (Nat.factorial k : ℝ)) * (shiftedAdj G ^ k) v w := by
  simp_rw [shiftedAdj_pow_spectral, Finset.mul_sum]
  have hsummable : ∀ j : Fin (Fintype.card V),
      Summable (fun k : ℕ =>
        (t ^ k / (Nat.factorial k : ℝ)) *
          (((Fintype.card V : ℝ) - lapEigenval G j) ^ k * lapEigenvec G j v * lapEigenvec G j w)) := by
    intro j
    have hbase : Summable (fun k : ℕ => (t * ((Fintype.card V : ℝ) - lapEigenval G j)) ^ k / (Nat.factorial k : ℝ)) :=
      Real.summable_pow_div_factorial _
    have hmul := hbase.mul_right (lapEigenvec G j v * lapEigenvec G j w)
    refine hmul.congr fun k => ?_
    rw [mul_pow]; ring
  rw [Summable.tsum_finsetSum (fun j _ => hsummable j)]
  rw [Finset.mul_sum]
  unfold heatKernel
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have htsum_j : ∑' k : ℕ,
      (t ^ k / (Nat.factorial k : ℝ)) *
        (((Fintype.card V : ℝ) - lapEigenval G j) ^ k * lapEigenvec G j v * lapEigenvec G j w) =
      Real.exp (t * ((Fintype.card V : ℝ) - lapEigenval G j)) *
        lapEigenvec G j v * lapEigenvec G j w := by
    have hrew : (fun k : ℕ =>
        (t ^ k / (Nat.factorial k : ℝ)) *
          (((Fintype.card V : ℝ) - lapEigenval G j) ^ k * lapEigenvec G j v * lapEigenvec G j w)) =
        fun k : ℕ => ((t * ((Fintype.card V : ℝ) - lapEigenval G j)) ^ k / (Nat.factorial k : ℝ)) *
          (lapEigenvec G j v * lapEigenvec G j w) := by
      ext k; rw [mul_pow]; ring
    rw [hrew, tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    ring
  rw [htsum_j, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  congr 2; congr 1; ring

lemma heatKernel_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} (ht : 0 ≤ t) (v w : V) :
    0 ≤ heatKernel G t v w := by
  rw [heatKernel_eq_shifted_tsum]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => ?_)
  exact mul_nonneg (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _)) (shiftedAdj_pow_nonneg G k v w)

lemma heatKernel_pos_of_reachable (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} (ht : 0 < t)
    {v w : V} (h : G.Reachable v w) : 0 < heatKernel G t v w := by
  rw [heatKernel_eq_shifted_tsum]
  refine mul_pos (Real.exp_pos _) ?_
  rcases h with ⟨p⟩
  have hterm_pos : 0 < (t ^ p.length / (Nat.factorial p.length : ℝ)) * (shiftedAdj G ^ p.length) v w := by
    have h1 : 0 < t ^ p.length / (Nat.factorial p.length : ℝ) := by positivity
    have h2 : (1 : ℝ) ≤ (shiftedAdj G ^ p.length) v w := shiftedAdj_pow_pos_of_walk G p
    nlinarith
  have hsummable : Summable (fun k : ℕ => (t ^ k / (Nat.factorial k : ℝ)) * (shiftedAdj G ^ k) v w) := by
    simp_rw [shiftedAdj_pow_spectral, Finset.mul_sum]
    refine summable_sum fun j _ => ?_
    have hbase : Summable (fun k : ℕ => (t * ((Fintype.card V : ℝ) - lapEigenval G j)) ^ k / (Nat.factorial k : ℝ)) :=
      Real.summable_pow_div_factorial _
    refine (hbase.mul_right (lapEigenvec G j v * lapEigenvec G j w)).congr fun k => ?_
    rw [mul_pow]; ring
  exact lt_of_lt_of_le hterm_pos (hsummable.le_tsum p.length fun k _ =>
    mul_nonneg (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)) (shiftedAdj_pow_nonneg G k v w))

lemma heatKernel_eq_zero_of_not_reachable (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ)
    {v w : V} (h : ¬ G.Reachable v w) : heatKernel G t v w = 0 := by
  rw [heatKernel_eq_shifted_tsum]
  have : ∀ k : ℕ, (t ^ k / (Nat.factorial k : ℝ)) * (shiftedAdj G ^ k) v w = 0 := fun k => by
    rw [shiftedAdj_pow_zero_of_not_reachable G k h, mul_zero]
  simp [this]

/-! ## Conditional Entropy `H(t)` and Its Exact Derivative (eq. `eq:Hprime`) -/

/-- Conditional entropy `H(t) = -(1/|V|) ∑_{w, v} P_t(w, v) log P_t(w, v)` in nats. -/
noncomputable def condEntropy (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  -(1 / (Fintype.card V : ℝ)) * ∑ w : V, ∑ v : V,
    heatKernel G t w v * Real.log (heatKernel G t w v)

lemma condEntropy_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    condEntropy G 0 = 0 := by
  unfold condEntropy
  have hsum : ∑ w : V, ∑ v : V, heatKernel G 0 w v * Real.log (heatKernel G 0 w v) = 0 := by
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
    rw [heatKernel_zero, Matrix.one_apply]
    split_ifs <;> simp
  rw [hsum, mul_zero]

/-- `H(t) ≤ log |V|` for all `t ≥ 0` (Gibbs' inequality / concavity of `x ↦ -x log x`). -/
lemma condEntropy_le_log_card [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 ≤ t) :
    condEntropy G t ≤ Real.log (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- For each row w, -∑_v p_v log p_v ≤ log n because ∑_v p_v log(1/(n p_v)) ≤ ∑_v p_v (1/(n p_v) - 1) = 0
  have hrow : ∀ w : V,
      -∑ v : V, heatKernel G t w v * Real.log (heatKernel G t w v) ≤ Real.log (Fintype.card V : ℝ) := by
    intro w
    have hsum1 : ∑ v : V, heatKernel G t w v = 1 := heatKernel_row_sum G t w
    have hterm : ∀ v : V,
        -heatKernel G t w v * Real.log (heatKernel G t w v) -
          heatKernel G t w v * Real.log (Fintype.card V : ℝ) ≤
        1 / (Fintype.card V : ℝ) - heatKernel G t w v := by
      intro v
      set p := heatKernel G t w v
      have hp : 0 ≤ p := heatKernel_nonneg G ht w v
      rcases eq_or_lt_of_le hp with hp0 | hp_pos
      · rw [← hp0]
        simp only [neg_zero, zero_mul, sub_zero, sub_self]
        positivity
      · have hlog : Real.log (1 / ((Fintype.card V : ℝ) * p)) ≤ 1 / ((Fintype.card V : ℝ) * p) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have h1 : p * Real.log (1 / ((Fintype.card V : ℝ) * p)) =
            -p * Real.log p - p * Real.log (Fintype.card V : ℝ) := by
          rw [one_div, Real.log_inv, Real.log_mul hn.ne' hp_pos.ne']
          ring
        have h2 : p * (1 / ((Fintype.card V : ℝ) * p) - 1) = 1 / (Fintype.card V : ℝ) - p := by
          field_simp [hn.ne', hp_pos.ne']
        linarith
    have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hterm v
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_le
    have hneg_sum : ∑ v : V, -heatKernel G t w v * Real.log (heatKernel G t w v) =
        -∑ v : V, heatKernel G t w v * Real.log (heatKernel G t w v) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hneg_sum, hsum1, one_mul] at hsum_le
    have hcancel : (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 := by
      field_simp [hn.ne']
    linarith
  unfold condEntropy
  have havg := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hrow w
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
  have h1 : -(1 / (Fintype.card V : ℝ)) * ∑ w : V, ∑ v : V,
      heatKernel G t w v * Real.log (heatKernel G t w v) =
      (1 / (Fintype.card V : ℝ)) * (-∑ w : V, ∑ v : V,
      heatKernel G t w v * Real.log (heatKernel G t w v)) := by ring
  rw [h1]
  calc (1 / (Fintype.card V : ℝ)) * (-∑ w : V, ∑ v : V,
        heatKernel G t w v * Real.log (heatKernel G t w v))
      ≤ (1 / (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left havg (by positivity)
    _ = Real.log (Fintype.card V : ℝ) := by field_simp [hn.ne']

/-- Exact derivative of conditional entropy `H'(t)` for `t > 0` (eq. `eq:Hprime`). -/
lemma hasDerivAt_condEntropy (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (condEntropy G)
      ((1 / (2 * (Fintype.card V : ℝ))) *
        ∑ w : V, ∑ x : V, ∑ y : V,
          if G.Adj x y then
            (heatKernel G t w x - heatKernel G t w y) *
              Real.log (heatKernel G t w x / heatKernel G t w y)
          else 0) t := by
  classical
  -- For each w, v: if G.Reachable w v, P_s(w, v) > 0 near t so d/ds (P_s log P_s) = P'_s (log P_t + 1);
  -- if ¬ G.Reachable w v, P_s(w, v) = 0 identically so derivative is 0.
  have hterm : ∀ w v : V,
      HasDerivAt (fun s => heatKernel G s w v * Real.log (heatKernel G s w v))
        (if G.Reachable w v then
          (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) *
            (Real.log (heatKernel G t w v) + 1)
         else 0) t := by
    intro w v
    by_cases hr : G.Reachable w v
    · rw [if_pos hr]
      have hpos : 0 < heatKernel G t w v := heatKernel_pos_of_reachable G ht hr
      have hP : HasDerivAt (fun s => heatKernel G s w v)
          (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) t := by
        have h := hasDerivAt_heatKernel G v w t
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => heatKernel_symm G s w v)
      have hlog : HasDerivAt (fun s => Real.log (heatKernel G s w v))
          ((-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) / heatKernel G t w v) t :=
        hP.log hpos.ne'
      convert hP.mul hlog using 1
      field_simp [hpos.ne']
      ring
    · rw [if_neg hr]
      have hzero : (fun s => heatKernel G s w v * Real.log (heatKernel G s w v)) = fun _ => 0 := by
        ext s; rw [heatKernel_eq_zero_of_not_reachable G s hr, zero_mul]
      rw [hzero]
      exact hasDerivAt_const t 0
  have hsum : HasDerivAt (condEntropy G)
      (-(1 / (Fintype.card V : ℝ)) *
        ∑ w : V, ∑ v : V,
          if G.Reachable w v then
            (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) *
              (Real.log (heatKernel G t w v) + 1)
          else 0) t := by
    unfold condEntropy
    exact (HasDerivAt.fun_sum fun w _ => HasDerivAt.fun_sum fun v _ => hterm w v).const_mul _
  convert hsum using 1
  -- Simplify each w-summand using L symmetry and ∑_{v ∈ comp(w)} (L f_w)(v) = 0
  have hw_eq : ∀ w : V,
      -(∑ v : V, if G.Reachable w v then
          (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) *
            (Real.log (heatKernel G t w v) + 1)
        else 0) =
      (1 / 2) * ∑ x : V, ∑ y : V,
        if G.Adj x y then
          (heatKernel G t w x - heatKernel G t w y) *
            Real.log (heatKernel G t w x / heatKernel G t w y)
        else 0 := by
    intro w
    set f : V → ℝ := fun u => heatKernel G t u w
    have hf_symm : ∀ u, heatKernel G t w u = f u := fun u => heatKernel_symm G t w u
    -- Note: if ¬ G.Reachable w v, then (L f) v = 0 as well!
    have hLf_zero : ∀ v, ¬ G.Reachable w v → (laplacian G *ᵥ f) v = 0 := by
      intro v hnv
      rw [laplacian_mulVec]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with hadj
      · have hnu : ¬ G.Reachable w u := fun hwu => hnv (hwu.trans hadj.symm.reachable)
        have hv0 : f v = 0 := by
          dsimp [f]; rw [heatKernel_symm]; exact heatKernel_eq_zero_of_not_reachable G t hnv
        have hu0 : f u = 0 := by
          dsimp [f]; rw [heatKernel_symm]; exact heatKernel_eq_zero_of_not_reachable G t hnu
        rw [hv0, hu0, sub_self]
      · rfl
    have hsum_Lf : ∑ v : V, (laplacian G *ᵥ f) v = 0 := by
      have := sum_mul_laplacian_eq G (fun _ => (1 : ℝ)) f
      simpa using this
    have h1 : -(∑ v : V, if G.Reachable w v then
          (-(laplacian G *ᵥ f) v) * (Real.log (heatKernel G t w v) + 1) else 0) =
        ∑ v : V, (Real.log (f v)) * (laplacian G *ᵥ f) v := by
      rw [← Finset.sum_neg_distrib]
      have hsplit : ∑ v : V, -(if G.Reachable w v then
            (-(laplacian G *ᵥ f) v) * (Real.log (heatKernel G t w v) + 1) else 0) =
          (∑ v : V, (Real.log (f v)) * (laplacian G *ᵥ f) v) + ∑ v : V, (laplacian G *ᵥ f) v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hr : G.Reachable w v
        · rw [if_pos hr, hf_symm v]; ring
        · rw [if_neg hr, hLf_zero v hr]; ring
      rw [hsplit, hsum_Lf, add_zero]
    rw [h1, sum_mul_laplacian_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hadj
    · rw [hf_symm x, hf_symm y]
      by_cases hrx : G.Reachable w x
      · have hry : G.Reachable w y := hrx.trans hadj.reachable
        have hfx : 0 < f x := by
          rw [← hf_symm x]; exact heatKernel_pos_of_reachable G ht hrx
        have hfy : 0 < f y := by
          rw [← hf_symm y]; exact heatKernel_pos_of_reachable G ht hry
        rw [Real.log_div hfx.ne' hfy.ne']; ring
      · have hry : ¬ G.Reachable w y := fun h => hrx (h.trans hadj.symm.reachable)
        have hfx0 : f x = 0 := by rw [← hf_symm x]; exact heatKernel_eq_zero_of_not_reachable G t hrx
        have hfy0 : f y = 0 := by rw [← hf_symm y]; exact heatKernel_eq_zero_of_not_reachable G t hry
        rw [hfx0, hfy0]; simp
    · rfl
  have hfinal : -(1 / (Fintype.card V : ℝ)) * ∑ w : V, ∑ v : V,
        (if G.Reachable w v then
          (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) *
            (Real.log (heatKernel G t w v) + 1)
        else 0) =
      (1 / (Fintype.card V : ℝ)) * ∑ w : V, -(∑ v : V,
        if G.Reachable w v then
          (-(laplacian G *ᵥ (fun u => heatKernel G t u w)) v) *
            (Real.log (heatKernel G t w v) + 1)
        else 0) := by
    rw [Finset.sum_neg_distrib]; ring
  rw [hfinal]
  simp_rw [hw_eq, ← Finset.mul_sum]
  ring

/-- On a bipartite graph `H : BipartiteInducedMatchingGraph X Y K`, the entropy derivative
simplifies to a sum over `w ∈ X ⊕ Y` and edges `e ∈ H.edgeSet`. -/
lemma hasDerivAt_condEntropy_bipartite {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {K : ℕ} (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (condEntropy H.toSimpleGraph)
      ((1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ w : X ⊕ Y, ∑ e ∈ H.edgeSet,
          (heatKernel H.toSimpleGraph t w (Sum.inl e.1) -
            heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) /
            heatKernel H.toSimpleGraph t w (Sum.inr e.2))) t := by
  convert hasDerivAt_condEntropy H.toSimpleGraph ht using 1
  have hinner : ∀ w : X ⊕ Y,
      ∑ x : X ⊕ Y, ∑ y : X ⊕ Y,
        (if H.toSimpleGraph.Adj x y then
          (heatKernel H.toSimpleGraph t w x - heatKernel H.toSimpleGraph t w y) *
            Real.log (heatKernel H.toSimpleGraph t w x / heatKernel H.toSimpleGraph t w y)
        else 0) =
      2 * ∑ e ∈ H.edgeSet,
        (heatKernel H.toSimpleGraph t w (Sum.inl e.1) -
          heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
        Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) /
          heatKernel H.toSimpleGraph t w (Sum.inr e.2)) := by
    intro w
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hll : ∑ x : X, ∑ x' : X,
        (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inl x') then
          (heatKernel H.toSimpleGraph t w (Sum.inl x) - heatKernel H.toSimpleGraph t w (Sum.inl x')) *
            Real.log (heatKernel H.toSimpleGraph t w (Sum.inl x) / heatKernel H.toSimpleGraph t w (Sum.inl x'))
        else 0) = 0 := by simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    have hrr : ∑ y : Y, ∑ y' : Y,
        (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inr y') then
          (heatKernel H.toSimpleGraph t w (Sum.inr y) - heatKernel H.toSimpleGraph t w (Sum.inr y')) *
            Real.log (heatKernel H.toSimpleGraph t w (Sum.inr y) / heatKernel H.toSimpleGraph t w (Sum.inr y'))
        else 0) = 0 := by simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    have hAdj_lr : ∀ x y, H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) ↔ (x, y) ∈ H.edgeSet :=
      fun _ _ => Iff.rfl
    have hAdj_rl : ∀ y x, H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) ↔ (x, y) ∈ H.edgeSet :=
      fun _ _ => Iff.rfl
    have hlr : ∑ x : X, ∑ y : Y,
        (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) then
          (heatKernel H.toSimpleGraph t w (Sum.inl x) - heatKernel H.toSimpleGraph t w (Sum.inr y)) *
            Real.log (heatKernel H.toSimpleGraph t w (Sum.inl x) / heatKernel H.toSimpleGraph t w (Sum.inr y))
        else 0) =
        ∑ e ∈ H.edgeSet,
          (heatKernel H.toSimpleGraph t w (Sum.inl e.1) -
            heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) /
            heatKernel H.toSimpleGraph t w (Sum.inr e.2)) := by
      simp_rw [hAdj_lr]
      rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
    have hrl : ∑ y : Y, ∑ x : X,
        (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) then
          (heatKernel H.toSimpleGraph t w (Sum.inr y) - heatKernel H.toSimpleGraph t w (Sum.inl x)) *
            Real.log (heatKernel H.toSimpleGraph t w (Sum.inr y) / heatKernel H.toSimpleGraph t w (Sum.inl x))
        else 0) =
        ∑ e ∈ H.edgeSet,
          (heatKernel H.toSimpleGraph t w (Sum.inl e.1) -
            heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) /
            heatKernel H.toSimpleGraph t w (Sum.inr e.2)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ x : X, ∀ y : Y,
          (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) then
            (heatKernel H.toSimpleGraph t w (Sum.inr y) - heatKernel H.toSimpleGraph t w (Sum.inl x)) *
              Real.log (heatKernel H.toSimpleGraph t w (Sum.inr y) / heatKernel H.toSimpleGraph t w (Sum.inl x))
          else 0) =
          if (x, y) ∈ H.edgeSet then
            (heatKernel H.toSimpleGraph t w (Sum.inl x) - heatKernel H.toSimpleGraph t w (Sum.inr y)) *
              Real.log (heatKernel H.toSimpleGraph t w (Sum.inl x) / heatKernel H.toSimpleGraph t w (Sum.inr y))
          else 0 := by
        intro x y
        rw [if_congr (hAdj_rl y x) rfl rfl]
        split_ifs with hxy
        · have hl : Real.log (heatKernel H.toSimpleGraph t w (Sum.inr y) / heatKernel H.toSimpleGraph t w (Sum.inl x)) =
              -Real.log (heatKernel H.toSimpleGraph t w (Sum.inl x) / heatKernel H.toSimpleGraph t w (Sum.inr y)) := by
            rw [← Real.log_inv, inv_div]
          rw [hl]; ring
        · rfl
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hll, hrr, hlr, hrl]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  ring

/-! ## Symmetrized Log-Sum Inequality -/

/-- One-sided log-sum inequality: if `p_i ≥ 0`, `q_i ≥ 0`, `(p_i = 0 ↔ q_i = 0)` on `s`,
and `P = ∑ p_i > 0`, `Q = ∑ q_i > 0`, then `P log(P/Q) ≤ ∑ p_i log(p_i/q_i)`. -/
lemma log_sum_ineq {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hzero : ∀ i ∈ s, p i = 0 ↔ q i = 0)
    (hP : 0 < ∑ i ∈ s, p i) (hQ : 0 < ∑ i ∈ s, q i) :
    (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  set P := ∑ i ∈ s, p i
  set Q := ∑ i ∈ s, q i
  have hterm : ∀ i ∈ s,
      p i * Real.log (P / Q) - p i * Real.log (p i / q i) ≤ (P / Q) * q i - p i := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
    · have hq0 : q i = 0 := (hzero i hi).mp hp0.symm
      rw [← hp0, hq0]; simp
    · have hq_pos : 0 < q i := lt_of_le_of_ne (hq i hi) (fun h => hp_pos.ne' ((hzero i hi).mpr h.symm))
      have hlog : Real.log ((P * q i) / (Q * p i)) ≤ (P * q i) / (Q * p i) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have h1 : p i * Real.log ((P * q i) / (Q * p i)) =
          p i * Real.log (P / Q) - p i * Real.log (p i / q i) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hP.ne' hq_pos.ne', Real.log_mul hQ.ne' hp_pos.ne',
          Real.log_div hP.ne' hQ.ne', Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      have h2 : p i * ((P * q i) / (Q * p i) - 1) = (P / Q) * q i - p i := by
        field_simp [hQ.ne', hp_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcancel : P / Q * Q - P = 0 := by field_simp [hQ.ne']; ring
  linarith

/-- Symmetrized log-sum inequality:
`(P - Q) log(P / Q) ≤ ∑ (p_i - q_i) log(p_i / q_i)`. -/
lemma symm_log_sum_ineq {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hzero : ∀ i ∈ s, p i = 0 ↔ q i = 0)
    (hP : 0 < ∑ i ∈ s, p i) (hQ : 0 < ∑ i ∈ s, q i) :
    (∑ i ∈ s, p i - ∑ i ∈ s, q i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, (p i - q i) * Real.log (p i / q i) := by
  have h1 := log_sum_ineq s p q hp hq hzero hP hQ
  have h2 := log_sum_ineq s q p hq hp (fun i hi => (hzero i hi).symm) hQ hP
  have hlog_lhs : Real.log ((∑ i ∈ s, q i) / (∑ i ∈ s, p i)) =
      -Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) := by
    rw [← Real.log_inv, inv_div]
  have hlog_rhs : ∀ i ∈ s, q i * Real.log (q i / p i) = -(q i * Real.log (p i / q i)) := by
    intro i _
    have hl : Real.log (q i / p i) = -Real.log (p i / q i) := by rw [← Real.log_inv, inv_div]
    rw [hl]; ring
  rw [hlog_lhs] at h2
  rw [Finset.sum_congr rfl hlog_rhs, Finset.sum_neg_distrib] at h2
  have hsum_eq : ∑ i ∈ s, (p i - q i) * Real.log (p i / q i) =
      (∑ i ∈ s, p i * Real.log (p i / q i)) - ∑ i ∈ s, q i * Real.log (p i / q i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  linarith

end GraphLaplacian

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
