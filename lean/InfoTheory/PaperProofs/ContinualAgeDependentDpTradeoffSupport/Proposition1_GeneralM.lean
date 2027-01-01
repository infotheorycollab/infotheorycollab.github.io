import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proposition 1: Near-Independent Exact Static Attainment for Every Finite `m`

Formalizes Proposition 1 (`prop:general-m`) of `main.tex`:
- Clipped geometric channel `K_geo^{(m)}` on `{0, ..., m}` with adjacent odds ratios `r(b, y)`.
- Kac–Murdock–Szegő determinant `det(E^{-|q - y|}) = (1 - E^{-2})^m > 0`.
- Ordinary generating-polynomial encoding of `S_m`-orbits in `MvPolynomial (Fin 4) ℝ`,
  proving `⋂_{y=0}^m im((S_y^{sym})^T) = {0}` and `∑_{y=0}^m ker(S_y^{sym}) = Sym_{S_m}`.
- Perturbation around the strictly positive `γ = 1` product solution yielding `γ_*(m, E) < 1`
  with strictly positive 1-step sufficient-statistic solutions on `[γ_*(m, E), 1]`,
  automatic stationarity `π_Y^T T = π_Y^T`, and exact static risk attainment.
-/

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory MvPolynomial

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Clipped Geometric Channel `K_geo^{(m)}` and Kac–Murdock–Szegő Determinant -/

/-- Clipped geometric channel `K_geo^{(m)}(q, y)` for `m ≥ 1`, `E > 1`, `q, y : Fin (m + 1)`. -/
noncomputable def kGeo (m : ℕ) (E : ℝ) (q y : Fin (m + 1)) : ℝ :=
  if y.1 = 0 then (E / (E + 1)) * E ^ (-(q.1 : ℤ))
  else if y.1 = m then (E / (E + 1)) * E ^ (-((m - q.1 : ℕ) : ℤ))
  else ((E - 1) / (E + 1)) * E ^ (-((Int.natAbs ((q.1 : ℤ) - (y.1 : ℤ)) : ℕ) : ℤ))

/-- Adjacent odds ratio `r(b, y) = E` for `b < y` and `E⁻¹` for `b ≥ y`. -/
noncomputable def geoOddsRatio (E : ℝ) (b y : ℕ) : ℝ :=
  if b < y then E else E⁻¹

lemma kGeo_pos {m : ℕ} {E : ℝ} (hE : 1 < E) (q y : Fin (m + 1)) :
    0 < kGeo m E q y := by
  unfold kGeo
  have hE0 : 0 < E := by linarith
  have hEp : 0 < E + 1 := by linarith
  have hEm : 0 < E - 1 := by linarith
  split_ifs <;> positivity

lemma kGeo_odds_ratio {m : ℕ} (hm : 1 ≤ m) {E : ℝ} (hE : 1 < E)
    (b : ℕ) (hb : b < m) (y : Fin (m + 1)) :
    kGeo m E ⟨b + 1, Nat.succ_lt_succ hb⟩ y =
      geoOddsRatio E b y.1 * kGeo m E ⟨b, Nat.lt_succ_of_lt hb⟩ y := by
  unfold kGeo geoOddsRatio
  have hE0 : E ≠ 0 := by linarith
  split_ifs with hy0 hym hby hby2 hby3
  · -- y = 0, b < 0 impossible
    omega
  · -- y = 0, ¬ b < 0
    have hz : (-((b + 1 : ℕ) : ℤ)) = -1 + -(b : ℤ) := by push_cast; ring
    rw [hz, zpow_add₀ hE0, zpow_neg_one]
    ring
  · -- y = m, b < m
    have hsub : ((m - (b + 1) : ℕ) : ℤ) = ((m - b : ℕ) : ℤ) - 1 := by omega
    have hz : (-((m - (b + 1) : ℕ) : ℤ)) = 1 + -((m - b : ℕ) : ℤ) := by omega
    rw [hz, zpow_add₀ hE0, zpow_one]
    ring
  · -- y = m, ¬ b < m impossible
    omega
  · -- 1 ≤ y ≤ m - 1, b < y
    have h1 : Int.natAbs (((b + 1 : ℕ) : ℤ) - (y.1 : ℤ)) = y.1 - (b + 1) := by omega
    have h2 : Int.natAbs ((b : ℤ) - (y.1 : ℤ)) = y.1 - b := by omega
    rw [h1, h2]
    have hz : (-((y.1 - (b + 1) : ℕ) : ℤ)) = 1 + -((y.1 - b : ℕ) : ℤ) := by omega
    rw [hz, zpow_add₀ hE0, zpow_one]
    ring
  · -- 1 ≤ y ≤ m - 1, b ≥ y
    have h1 : Int.natAbs (((b + 1 : ℕ) : ℤ) - (y.1 : ℤ)) = b + 1 - y.1 := by omega
    have h2 : Int.natAbs ((b : ℤ) - (y.1 : ℤ)) = b - y.1 := by omega
    rw [h1, h2]
    have hz : (-((b + 1 - y.1 : ℕ) : ℤ)) = -1 + -((b - y.1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_add₀ hE0, zpow_neg_one]
    ring

/-- Kac–Murdock–Szegő matrix `T_{q, y} = E^{-|q - y|}` on `Fin (m + 1)`. -/
noncomputable def kmsMatrix (m : ℕ) (E : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun q y => E ^ (-((Int.natAbs ((q.1 : ℤ) - (y.1 : ℤ)) : ℕ) : ℤ))

/-- **Kac–Murdock–Szegő determinant identity:** `det(E^{-|q - y|}) = (1 - E^{-2})^m`. -/
theorem kmsMatrix_det (m : ℕ) {E : ℝ} (hE : 1 < E) :
    (kmsMatrix m E).det = (1 - E ^ (-2 : ℤ)) ^ m := by
  have hE0 : E ≠ 0 := by linarith
  -- Unit lower-bidiagonal L: L_{i,i} = 1, L_{i,i-1} = -E⁻¹, else 0
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = j then 1
      else if i.1 = j.1 + 1 then -E⁻¹
      else 0
  -- Upper triangular U = L * T
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L * kmsMatrix m E
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    simp only [L, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd h1 (ne_of_lt hij')
    · omega
    · rfl
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hU_entry : ∀ i j : Fin (m + 1),
      U i j = if i.1 = 0 then kmsMatrix m E i j
              else kmsMatrix m E i j - E⁻¹ * kmsMatrix m E ⟨i.1 - 1, by omega⟩ j := by
    intro i j
    simp only [U, Matrix.mul_apply, L, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have h1 : i ≠ k := hki.symm
        have h2 : i.1 ≠ k.1 + 1 := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hi0]
      let im1 : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
      have him1_ne : im1 ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp [im1] at this; omega
      rw [Finset.sum_eq_add i im1 him1_ne.symm]
      · simp only [ite_true, one_mul]
        have h1 : i ≠ im1 := him1_ne.symm
        have h2 : i.1 = im1.1 + 1 := by dsimp [im1]; omega
        simp [h1, h2]; ring
      · intro k _ ⟨hki, hkim1⟩
        have h1 : i ≠ k := hki.symm
        have h2 : i.1 ≠ k.1 + 1 := by
          intro heq
          apply hkim1
          ext; dsimp [im1]; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro h; exact absurd (Finset.mem_univ im1) h
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [hU_entry i j]
    have hi0 : i.1 ≠ 0 := by omega
    rw [if_neg hi0]
    simp only [kmsMatrix, Matrix.of_apply]
    have h1 : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
    have h2 : Int.natAbs (((i.1 - 1 : ℕ) : ℤ) - (j.1 : ℤ)) = i.1 - 1 - j.1 := by omega
    rw [h1, h2]
    have hz : (-((i.1 - j.1 : ℕ) : ℤ)) = -1 + -((i.1 - 1 - j.1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_add₀ hE0, zpow_neg_one]
    ring
  have hU_diag : ∀ i : Fin (m + 1),
      U i i = if i.1 = 0 then 1 else 1 - E ^ (-2 : ℤ) := by
    intro i
    rw [hU_entry i i]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, if_pos hi0]
      simp [kmsMatrix]
    · rw [if_neg hi0, if_neg hi0]
      simp only [kmsMatrix, Matrix.of_apply, sub_self, Int.natAbs_zero, Nat.cast_zero,
        neg_zero, zpow_zero]
      have h1 : Int.natAbs (((i.1 - 1 : ℕ) : ℤ) - (i.1 : ℤ)) = 1 := by omega
      rw [h1]
      have h2 : E⁻¹ * E ^ (-((1 : ℕ) : ℤ)) = E ^ (-2 : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hE0]; norm_num
      rw [h2]
  have hU_det : U.det = (1 - E ^ (-2 : ℤ)) ^ m := by
    rw [Matrix.det_of_upperTriangular hU_tri]
    simp_rw [hU_diag]
    rw [Fin.prod_univ_succ]
    simp [Finset.prod_const, Finset.card_univ]
  have hmul : U.det = L.det * (kmsMatrix m E).det := Matrix.det_mul L (kmsMatrix m E)
  rw [hL_det, one_mul] at hmul
  rw [← hmul, hU_det]

lemma kmsMatrix_det_pos (m : ℕ) {E : ℝ} (hE : 1 < E) :
    0 < (kmsMatrix m E).det := by
  rw [kmsMatrix_det m hE]
  have h1 : E ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, inv_lt_one_iff₀]
    right
    have : 1 < E ^ (2 : ℤ) := by norm_cast; nlinarith
    exact this
  exact pow_pos (by linarith) m

/-! ### 2. `S_m`-Orbits and Ordinary Generating-Polynomial Surjectivity -/

/-- `S_m`-orbits of `(x_1, x_2) ∈ {0, 1}^{2m}` indexed by transition-count quadruples
`n = (n_{00}, n_{01}, n_{10}, n_{11})` with `n 0 + n 1 + n 2 + n 3 = m`. -/
def Orbit4 (m : ℕ) := { n : Fin 4 → ℕ // n 0 + n 1 + n 2 + n 3 = m }

instance (m : ℕ) : DecidableEq (Orbit4 m) := inferInstanceAs (DecidableEq { n : Fin 4 → ℕ // _ })

noncomputable instance (m : ℕ) : Fintype (Orbit4 m) := by
  let emb : Orbit4 m ↪ (Fin 4 → Fin (m + 1)) :=
    { toFun := fun n i => ⟨n.1 i, by
        have h := n.2
        have hi : n.1 i ≤ m := by
          fin_cases i
          · change n.1 0 ≤ m; omega
          · change n.1 1 ≤ m; omega
          · change n.1 2 ≤ m; omega
          · change n.1 3 ≤ m; omega
        omega⟩
      inj' := fun a b h => by
        exact Subtype.ext (funext fun i => congrArg (fun f => (f i).1) h) }
  exact Fintype.ofInjective emb emb.injective

instance (m : ℕ) : Nonempty (Orbit4 m) :=
  ⟨⟨fun i => if i = 0 then m else 0, by simp⟩⟩

/-- Current weight `w₂(n) = n_{01} + n_{11}`. -/
def orbitW2 {m : ℕ} (n : Orbit4 m) : ℕ := n.1 1 + n.1 3

/-- Previous weight `w₁(n) = n_{10} + n_{11}`. -/
def orbitW1 {m : ℕ} (n : Orbit4 m) : ℕ := n.1 2 + n.1 3

/-- Increment coordinate `c : Fin 4` of an `Orbit4 m` to produce an `Orbit4 (m + 1)`. -/
def orbitInc {m : ℕ} (n : Orbit4 m) (c : Fin 4) : Orbit4 (m + 1) :=
  ⟨Function.update n.1 c (n.1 c + 1), by
    have h := n.2
    fin_cases c <;> simp [Function.update] <;> omega⟩

/-- Reduced `S_m`-symmetric sufficiency operator `S_y^{sym} : (Orbit4 (m+1) → ℝ) →ₗ[ℝ] (Orbit4 m → ℝ)`
for `m + 1` users and label `y : Fin (m + 2)`. -/
noncomputable def symSuffOp (m : ℕ) (E : ℝ) (y : Fin (m + 2)) :
    (Orbit4 (m + 1) → ℝ) →ₗ[ℝ] (Orbit4 m → ℝ) where
  toFun W k :=
    W (orbitInc k 1) + W (orbitInc k 3) -
      geoOddsRatio E (orbitW2 k) y.1 * (W (orbitInc k 0) + W (orbitInc k 2))
  map_add' W₁ W₂ := by ext k; simp; ring
  map_smul' c W := by ext k; simp; ring

/-- Transpose `(S_y^{sym})^T : (Orbit4 m → ℝ) →ₗ[ℝ] (Orbit4 (m+1) → ℝ)` defined via
dot-product adjointness. -/
noncomputable def symSuffOpTranspose (m : ℕ) (E : ℝ) (y : Fin (m + 2)) :
    (Orbit4 m → ℝ) →ₗ[ℝ] (Orbit4 (m + 1) → ℝ) where
  toFun μ n :=
    ∑ k : Orbit4 m,
      ((if orbitInc k 1 = n then (1 : ℝ) else 0) +
       (if orbitInc k 3 = n then (1 : ℝ) else 0) -
       geoOddsRatio E (orbitW2 k) y.1 *
         ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
          (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k
  map_add' μ₁ μ₂ := by
    ext n; simp only [Pi.add_apply, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  map_smul' c μ := by
    ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

lemma dot_symSuffOp_eq_transpose (m : ℕ) (E : ℝ) (y : Fin (m + 2))
    (W : Orbit4 (m + 1) → ℝ) (μ : Orbit4 m → ℝ) :
    ∑ k : Orbit4 m, symSuffOp m E y W k * μ k =
      ∑ n : Orbit4 (m + 1), W n * symSuffOpTranspose m E y μ n := by
  simp only [symSuffOp, symSuffOpTranspose, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : ∀ k : Orbit4 m,
      (W (orbitInc k 1) + W (orbitInc k 3) -
        geoOddsRatio E (orbitW2 k) y.1 * (W (orbitInc k 0) + W (orbitInc k 2))) * μ k =
      ∑ n : Orbit4 (m + 1),
        W n * (((if orbitInc k 1 = n then (1 : ℝ) else 0) +
                (if orbitInc k 3 = n then (1 : ℝ) else 0) -
                geoOddsRatio E (orbitW2 k) y.1 *
                  ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
                   (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) := by
    intro k
    have hsplit : ∀ n : Orbit4 (m + 1),
        W n * (((if orbitInc k 1 = n then (1 : ℝ) else 0) +
                (if orbitInc k 3 = n then (1 : ℝ) else 0) -
                geoOddsRatio E (orbitW2 k) y.1 *
                  ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
                   (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) =
        (W n * ((if orbitInc k 1 = n then (1 : ℝ) else 0) * μ k) +
         W n * ((if orbitInc k 3 = n then (1 : ℝ) else 0) * μ k)) -
        (W n * (geoOddsRatio E (orbitW2 k) y.1 * ((if orbitInc k 0 = n then (1 : ℝ) else 0) * μ k)) +
         W n * (geoOddsRatio E (orbitW2 k) y.1 * ((if orbitInc k 2 = n then (1 : ℝ) else 0) * μ k))) :=
      fun n => by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum : ∀ c : Fin 4,
        ∑ n : Orbit4 (m + 1), W n * ((if orbitInc k c = n then (1 : ℝ) else 0) * μ k) =
          W (orbitInc k c) * μ k := by
      intro c
      rw [Finset.sum_eq_single (orbitInc k c)]
      · simp
      · intro n _ hne; rw [if_neg hne.symm]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∀ c : Fin 4,
        ∑ n : Orbit4 (m + 1),
          W n * (geoOddsRatio E (orbitW2 k) y.1 * ((if orbitInc k c = n then (1 : ℝ) else 0) * μ k)) =
          geoOddsRatio E (orbitW2 k) y.1 * (W (orbitInc k c) * μ k) := by
      intro c
      rw [Finset.sum_eq_single (orbitInc k c)]
      · simp; ring
      · intro n _ hne; rw [if_neg hne.symm]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum, hsum2]
    ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum]

/-- Monomial `z^n = z₀^{n₀} z₁^{n₁} z₂^{n₂} z₃^{n₃}` in `MvPolynomial (Fin 4) ℝ`. -/
noncomputable def orbitMonomial {m : ℕ} (n : Orbit4 m) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n.1) 1

lemma orbitMonomial_inc {m : ℕ} (k : Orbit4 m) (c : Fin 4) :
    MvPolynomial.X c * orbitMonomial k = orbitMonomial (orbitInc k c) := by
  unfold orbitMonomial orbitInc
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun s => MvPolynomial.monomial s (1 : ℝ)) ?_
  apply Finsupp.ext
  intro i
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    Function.update]
  by_cases hi : c = i
  · subst hi; simp [add_comm]
  · simp [hi, Ne.symm hi]

/-- Layer-`w` ordinary generating polynomial of `Λ : Orbit4 (m+1) → ℝ`. -/
noncomputable def layerPolyLam {m : ℕ} (Λ : Orbit4 (m + 1) → ℝ) (w : ℕ) :
    MvPolynomial (Fin 4) ℝ :=
  ∑ n : Orbit4 (m + 1), if orbitW2 n = w then MvPolynomial.C (Λ n) * orbitMonomial n else 0

/-- Layer-`b` ordinary generating polynomial of `μ : Orbit4 m → ℝ`. -/
noncomputable def layerPolyMu {m : ℕ} (μ : Orbit4 m → ℝ) (b : ℕ) :
    MvPolynomial (Fin 4) ℝ :=
  ∑ k : Orbit4 m, if orbitW2 k = b then MvPolynomial.C (μ k) * orbitMonomial k else 0

lemma layerPolyLam_eq_zero_iff {m : ℕ} (Λ : Orbit4 (m + 1) → ℝ) :
    (∀ w : ℕ, layerPolyLam Λ w = 0) ↔ Λ = 0 := by
  constructor
  · intro h
    ext n
    have hw := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm n.1)) (h (orbitW2 n))
    simp only [layerPolyLam, map_sum, map_zero] at hw
    rw [Finset.sum_eq_single n] at hw
    · simp [orbitMonomial, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul] at hw
      exact hw
    · intro n' _ hne
      split_ifs with h2
      · simp only [orbitMonomial, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial]
        have hne' : Finsupp.equivFunOnFinite.symm n'.1 ≠ Finsupp.equivFunOnFinite.symm n.1 := by
          intro heq
          apply hne
          exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq)
        simp [hne']
      · simp
    · intro hn; exact absurd (Finset.mem_univ n) hn
  · rintro rfl w
    simp [layerPolyLam]

lemma layerPolyMu_eq_zero_iff {m : ℕ} (μ : Orbit4 m → ℝ) :
    (∀ b : ℕ, layerPolyMu μ b = 0) ↔ μ = 0 := by
  constructor
  · intro h
    ext k
    have hb := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm k.1)) (h (orbitW2 k))
    simp only [layerPolyMu, map_sum, map_zero] at hb
    rw [Finset.sum_eq_single k] at hb
    · simp [orbitMonomial, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul] at hb
      exact hb
    · intro k' _ hne
      split_ifs with h2
      · simp only [orbitMonomial, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial]
        have hne' : Finsupp.equivFunOnFinite.symm k'.1 ≠ Finsupp.equivFunOnFinite.symm k.1 := by
          intro heq
          apply hne
          exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq)
        simp [hne']
      · simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rintro rfl b
    simp [layerPolyMu]

/-- Exact ordinary generating-polynomial transpose identity at layer `w`:
`Λ̂_w = (z₁ + z₃) μ̂_{w-1} - r(w, y) (z₀ + z₂) μ̂_w`. -/
lemma layerPoly_transpose_eq (m : ℕ) (E : ℝ) (y : Fin (m + 2)) (μ : Orbit4 m → ℝ) (w : ℕ) :
    layerPolyLam (symSuffOpTranspose m E y μ) w =
      (if w = 0 then 0 else (MvPolynomial.X 1 + MvPolynomial.X 3) * layerPolyMu μ (w - 1)) -
      MvPolynomial.C (geoOddsRatio E w y.1) *
        ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu μ w) := by
  -- Expand LHS by definition of symSuffOpTranspose and swap sums
  unfold layerPolyLam symSuffOpTranspose
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hexp : ∀ n : Orbit4 (m + 1),
      (if orbitW2 n = w then
        MvPolynomial.C (∑ k : Orbit4 m,
          ((if orbitInc k 1 = n then (1 : ℝ) else 0) +
           (if orbitInc k 3 = n then (1 : ℝ) else 0) -
           geoOddsRatio E (orbitW2 k) y.1 *
             ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
              (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) * orbitMonomial n
      else 0) =
      ∑ k : Orbit4 m,
        if orbitW2 n = w then
          MvPolynomial.C (((if orbitInc k 1 = n then (1 : ℝ) else 0) +
                           (if orbitInc k 3 = n then (1 : ℝ) else 0) -
                           geoOddsRatio E (orbitW2 k) y.1 *
                             ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
                              (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) * orbitMonomial n
        else 0 := by
    intro n
    split_ifs
    · rw [map_sum, Finset.sum_mul]
    · simp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  -- Evaluate inner sum over n for each k
  have hinner : ∀ k : Orbit4 m,
      (∑ n : Orbit4 (m + 1),
        if orbitW2 n = w then
          MvPolynomial.C (((if orbitInc k 1 = n then (1 : ℝ) else 0) +
                           (if orbitInc k 3 = n then (1 : ℝ) else 0) -
                           geoOddsRatio E (orbitW2 k) y.1 *
                             ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
                              (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) * orbitMonomial n
        else 0) =
      (if w = 0 then 0
       else if orbitW2 k = w - 1 then
         (MvPolynomial.X 1 + MvPolynomial.X 3) * (MvPolynomial.C (μ k) * orbitMonomial k)
       else 0) -
      (if orbitW2 k = w then
         MvPolynomial.C (geoOddsRatio E w y.1) *
           ((MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.C (μ k) * orbitMonomial k))
       else 0) := by
    intro k
    have hw_inc0 : orbitW2 (orbitInc k 0) = orbitW2 k := by
      simp [orbitW2, orbitInc, Function.update]
    have hw_inc1 : orbitW2 (orbitInc k 1) = orbitW2 k + 1 := by
      simp [orbitW2, orbitInc, Function.update]; omega
    have hw_inc2 : orbitW2 (orbitInc k 2) = orbitW2 k := by
      simp [orbitW2, orbitInc, Function.update]
    have hw_inc3 : orbitW2 (orbitInc k 3) = orbitW2 k + 1 := by
      simp [orbitW2, orbitInc, Function.update]; omega
    have hsplit : ∀ n : Orbit4 (m + 1),
        (if orbitW2 n = w then
          MvPolynomial.C (((if orbitInc k 1 = n then (1 : ℝ) else 0) +
                           (if orbitInc k 3 = n then (1 : ℝ) else 0) -
                           geoOddsRatio E (orbitW2 k) y.1 *
                             ((if orbitInc k 0 = n then (1 : ℝ) else 0) +
                              (if orbitInc k 2 = n then (1 : ℝ) else 0))) * μ k) * orbitMonomial n
        else 0) =
        (if orbitW2 n = w ∧ orbitInc k 1 = n then MvPolynomial.C (μ k) * orbitMonomial n else 0) +
        (if orbitW2 n = w ∧ orbitInc k 3 = n then MvPolynomial.C (μ k) * orbitMonomial n else 0) -
        (if orbitW2 n = w ∧ orbitInc k 0 = n then
          MvPolynomial.C (geoOddsRatio E (orbitW2 k) y.1) * (MvPolynomial.C (μ k) * orbitMonomial n) else 0) -
        (if orbitW2 n = w ∧ orbitInc k 2 = n then
          MvPolynomial.C (geoOddsRatio E (orbitW2 k) y.1) * (MvPolynomial.C (μ k) * orbitMonomial n) else 0) := by
      intro n
      by_cases hwn : orbitW2 n = w
      · simp only [hwn, true_and, ite_true]
        simp only [sub_mul, add_mul, map_sub, map_add, map_mul]
        split_ifs <;> simp <;> ring
      · simp [hwn]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcollapse : ∀ (c : Fin 4) (val : Orbit4 (m + 1) → MvPolynomial (Fin 4) ℝ),
        (∑ n : Orbit4 (m + 1), if orbitW2 n = w ∧ orbitInc k c = n then val n else 0) =
        if orbitW2 (orbitInc k c) = w then val (orbitInc k c) else 0 := by
      intro c val
      rw [Finset.sum_eq_single (orbitInc k c)]
      · simp
      · intro n _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse 1, hcollapse 3, hcollapse 0, hcollapse 2,
        hw_inc1, hw_inc3, hw_inc0, hw_inc2,
        ← orbitMonomial_inc k 1, ← orbitMonomial_inc k 3,
        ← orbitMonomial_inc k 0, ← orbitMonomial_inc k 2]
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, zero_add]
      by_cases hk0 : orbitW2 k = 0
      · simp only [hk0, ite_true]; ring
      · simp [hk0]
    · simp only [hw0, ite_false]
      have hiff : orbitW2 k + 1 = w ↔ orbitW2 k = w - 1 := by omega
      simp only [hiff]
      by_cases hk1 : orbitW2 k = w - 1 <;> by_cases hk2 : orbitW2 k = w
      · omega
      · simp only [hk2, hk1, ite_true, ite_false]; split_ifs <;> first | omega | ring
      · simp only [hk1, hk2, ite_true, ite_false]; split_ifs <;> first | omega | ring
      · simp only [hk1, hk2, ite_false]; ring
  simp_rw [hinner, Finset.sum_sub_distrib]
  congr 1
  · by_cases hw0 : w = 0
    · simp [hw0]
    · simp only [hw0, ite_false, layerPolyMu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  · simp only [layerPolyMu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [mul_assoc]

/-- **Key Polynomial Cancellation Lemma (`prop:general-m`):**
For every `m ≥ 0` (so `m + 1` users) and `E > 1`,
`⋂_{y=0}^{m+1} im((S_y^{sym})^T) = {0}` on `Orbit4 (m + 1) → ℝ`. -/
theorem symSuffOpTranspose_inter_eq_zero (m : ℕ) {E : ℝ} (hE : 1 < E)
    (Λ : Orbit4 (m + 1) → ℝ)
    (hΛ : ∀ y : Fin (m + 2), ∃ μ : Orbit4 m → ℝ, symSuffOpTranspose m E y μ = Λ) :
    Λ = 0 := by
  choose μ hμ using hΛ
  have hA_ne : (MvPolynomial.X (1 : Fin 4) + MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
    intro h
    have hne : Finsupp.single (3 : Fin 4) 1 ≠ Finsupp.single (1 : Fin 4) 1 := by
      intro heq; have := congrArg (fun f => f 3) heq; simp at this
    have := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (1 : Fin 4) 1)) h
    simp [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_X, hne] at this
  have hB_ne : (MvPolynomial.X (0 : Fin 4) + MvPolynomial.X 2 : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
    intro h
    have hne : Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single (0 : Fin 4) 1 := by
      intro heq; have := congrArg (fun f => f 2) heq; simp at this
    have := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (0 : Fin 4) 1)) h
    simp [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_X, hne] at this
  have hrel : ∀ (y : Fin (m + 2)) (w : ℕ),
      layerPolyLam Λ w =
        (if w = 0 then 0 else (MvPolynomial.X 1 + MvPolynomial.X 3) * layerPolyMu (μ y) (w - 1)) -
        MvPolynomial.C (geoOddsRatio E w y.1) *
          ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y) w) := by
    intro y w
    rw [← hμ y]
    exact layerPoly_transpose_eq m E y (μ y) w
  have hmu_gt : ∀ (y : Fin (m + 2)) (b : ℕ), m < b → layerPolyMu (μ y) b = 0 := by
    intro y b hb
    unfold layerPolyMu
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : orbitW2 k ≤ m := by
      have := k.2; unfold orbitW2; omega
    have hne : orbitW2 k ≠ b := by omega
    simp [hne]
  -- Downward induction: for every b ≤ m, all y ≤ b + 1 share the same layerPolyMu (μ y) b
  have hdown : ∀ (d : ℕ) (b : ℕ), b + d = m →
      ∀ (y₁ y₂ : Fin (m + 2)), y₁.1 ≤ b + 1 → y₂.1 ≤ b + 1 →
        layerPolyMu (μ y₁) b = layerPolyMu (μ y₂) b := by
    intro d
    induction d with
    | zero =>
      intro b hb y₁ y₂ _ _
      have hbm : b = m := by omega
      rw [hbm]
      -- Layer w = m + 1: layerPolyMu (μ y) (m + 1) = 0
      have h1 := hrel y₁ (m + 1)
      have h2 := hrel y₂ (m + 1)
      rw [hmu_gt y₁ (m + 1) (Nat.lt_succ_self m)] at h1
      rw [hmu_gt y₂ (m + 1) (Nat.lt_succ_self m)] at h2
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, mul_zero, sub_zero] at h1 h2
      exact mul_left_cancel₀ hA_ne (h1.symm.trans h2)
    | succ d ih =>
      intro b hb y₁ y₂ hy₁ hy₂
      -- Apply ih at b + 1: since y₁, y₂ ≤ b + 1 ≤ (b + 1) + 1, μ^{y₁}_{b+1} = μ^{y₂}_{b+1}
      have hnext : layerPolyMu (μ y₁) (b + 1) = layerPolyMu (μ y₂) (b + 1) :=
        ih (b + 1) (by omega) y₁ y₂ (by omega) (by omega)
      -- Also r(b + 1, y₁) = E⁻¹ = r(b + 1, y₂) since ¬ (b + 1 < y₁) and ¬ (b + 1 < y₂)
      have hr1 : geoOddsRatio E (b + 1) y₁.1 = E⁻¹ := by
        unfold geoOddsRatio; rw [if_neg (by omega)]
      have hr2 : geoOddsRatio E (b + 1) y₂.1 = E⁻¹ := by
        unfold geoOddsRatio; rw [if_neg (by omega)]
      have h1 := hrel y₁ (b + 1)
      have h2 := hrel y₂ (b + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel] at h1 h2
      rw [hr1, hnext] at h1
      rw [hr2] at h2
      have heq : (MvPolynomial.X 1 + MvPolynomial.X 3) * layerPolyMu (μ y₁) b =
          (MvPolynomial.X 1 + MvPolynomial.X 3) * layerPolyMu (μ y₂) b := by
        have h12 := h1.symm.trans h2
        exact sub_left_inj.mp h12
      exact mul_left_cancel₀ hA_ne heq
  -- Upward induction: for every b ≤ m, layerPolyMu (μ y) b = 0 for all y
  have hup : ∀ b : ℕ, b ≤ m → ∀ y : Fin (m + 2), layerPolyMu (μ y) b = 0 := by
    intro b
    induction b with
    | zero =>
      intro _
      -- Layer w = 0: Λ̂_0 = - r(0, y) * B * μ̂_0^{(y)}
      let y0 : Fin (m + 2) := ⟨0, by omega⟩
      let y1 : Fin (m + 2) := ⟨1, by omega⟩
      have heq01 : layerPolyMu (μ y0) 0 = layerPolyMu (μ y1) 0 :=
        hdown m 0 (by omega) y0 y1 (by simp [y0]) (by simp [y1])
      have h0 := hrel y0 0
      have h1 := hrel y1 0
      simp only [ite_true, zero_sub] at h0 h1
      rw [heq01] at h0
      have hr0 : geoOddsRatio E 0 y0.1 = E⁻¹ := by simp [geoOddsRatio, y0]
      have hr1 : geoOddsRatio E 0 y1.1 = E := by simp [geoOddsRatio, y1]
      rw [hr0] at h0; rw [hr1] at h1
      have hdiff : MvPolynomial.C (E - E⁻¹) *
          ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y1) 0) = 0 := by
        have h01 : -(MvPolynomial.C E⁻¹ * ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y1) 0)) =
            -(MvPolynomial.C E * ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y1) 0)) :=
          h0.symm.trans h1
        rw [map_sub, sub_mul]
        exact sub_eq_zero.mpr (neg_inj.mp h01).symm
      have hEmE : E - E⁻¹ ≠ 0 := by
        have hE0 : 0 < E := by linarith
        have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
        linarith
      have hCne : (MvPolynomial.C (E - E⁻¹) : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
        intro hc
        have := congrArg (MvPolynomial.coeffAddMonoidHom 0) hc
        simp [MvPolynomial.coeffAddMonoidHom_apply] at this
        exact hEmE this
      have hmu1_zero : layerPolyMu (μ y1) 0 = 0 := by
        have h1' : (MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y1) 0 = 0 :=
          mul_left_cancel₀ hCne (by simpa using hdiff)
        exact mul_left_cancel₀ hB_ne (by simpa using h1')
      have hL0_zero : layerPolyLam Λ 0 = 0 := by
        rw [h1, hmu1_zero, mul_zero, mul_zero, neg_zero]
      intro y
      have hy := hrel y 0
      simp only [ite_true, zero_sub] at hy
      rw [hL0_zero] at hy
      have hry_ne : geoOddsRatio E 0 y.1 ≠ 0 := by
        unfold geoOddsRatio; split_ifs <;> positivity
      have hCy_ne : (MvPolynomial.C (geoOddsRatio E 0 y.1) : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
        intro hc
        have := congrArg (MvPolynomial.coeffAddMonoidHom 0) hc
        simp [MvPolynomial.coeffAddMonoidHom_apply] at this
        exact hry_ne this
      have hprod0 : MvPolynomial.C (geoOddsRatio E 0 y.1) *
          ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y) 0) = 0 := by
        exact neg_eq_zero.mp hy.symm
      have h1' : (MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y) 0 = 0 :=
        mul_left_cancel₀ hCy_ne (by simpa using hprod0)
      exact mul_left_cancel₀ hB_ne (by simpa using h1')
    | succ b ih =>
      intro hbm
      have hprev : ∀ y : Fin (m + 2), layerPolyMu (μ y) b = 0 := ih (by omega)
      let yb : Fin (m + 2) := ⟨b + 1, by omega⟩
      let yb1 : Fin (m + 2) := ⟨b + 2, by omega⟩
      have heq_b : layerPolyMu (μ yb) (b + 1) = layerPolyMu (μ yb1) (b + 1) :=
        hdown (m - (b + 1)) (b + 1) (by omega) yb yb1 (by simp [yb]) (by simp [yb1])
      have h0 := hrel yb (b + 1)
      have h1 := hrel yb1 (b + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, hprev, mul_zero, zero_sub] at h0 h1
      rw [heq_b] at h0
      have hr0 : geoOddsRatio E (b + 1) yb.1 = E⁻¹ := by simp [geoOddsRatio, yb]
      have hr1 : geoOddsRatio E (b + 1) yb1.1 = E := by simp [geoOddsRatio, yb1]
      rw [hr0] at h0; rw [hr1] at h1
      have hdiff : MvPolynomial.C (E - E⁻¹) *
          ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ yb1) (b + 1)) = 0 := by
        have h01 := h0.symm.trans h1
        rw [map_sub, sub_mul]
        exact sub_eq_zero.mpr (neg_inj.mp h01).symm
      have hEmE : E - E⁻¹ ≠ 0 := by
        have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
        linarith
      have hCne : (MvPolynomial.C (E - E⁻¹) : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
        intro hc
        have := congrArg (MvPolynomial.coeffAddMonoidHom 0) hc
        simp [MvPolynomial.coeffAddMonoidHom_apply] at this
        exact hEmE this
      have hmu1_zero : layerPolyMu (μ yb1) (b + 1) = 0 := by
        have h1' : (MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ yb1) (b + 1) = 0 :=
          mul_left_cancel₀ hCne (by simpa using hdiff)
        exact mul_left_cancel₀ hB_ne (by simpa using h1')
      have hLb_zero : layerPolyLam Λ (b + 1) = 0 := by
        rw [h1, hmu1_zero, mul_zero, mul_zero, neg_zero]
      intro y
      have hy := hrel y (b + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, hprev, mul_zero, zero_sub] at hy
      rw [hLb_zero] at hy
      have hry_ne : geoOddsRatio E (b + 1) y.1 ≠ 0 := by
        unfold geoOddsRatio; split_ifs <;> positivity
      have hCy_ne : (MvPolynomial.C (geoOddsRatio E (b + 1) y.1) : MvPolynomial (Fin 4) ℝ) ≠ 0 := by
        intro hc
        have := congrArg (MvPolynomial.coeffAddMonoidHom 0) hc
        simp [MvPolynomial.coeffAddMonoidHom_apply] at this
        exact hry_ne this
      have hprod0 : MvPolynomial.C (geoOddsRatio E (b + 1) y.1) *
          ((MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y) (b + 1)) = 0 :=
        neg_eq_zero.mp hy.symm
      have h1' : (MvPolynomial.X 0 + MvPolynomial.X 2) * layerPolyMu (μ y) (b + 1) = 0 :=
        mul_left_cancel₀ hCy_ne (by simpa using hprod0)
      exact mul_left_cancel₀ hB_ne (by simpa using h1')
  -- Conclude Λ̂_w = 0 for all w, hence Λ = 0
  rw [← layerPolyLam_eq_zero_iff]
  intro w
  let y0 : Fin (m + 2) := ⟨0, by omega⟩
  have h := hrel y0 w
  have hmu_all : ∀ b : ℕ, layerPolyMu (μ y0) b = 0 := fun b =>
    if hb : b ≤ m then hup b hb y0 else hmu_gt y0 b (by omega)
  rw [hmu_all w] at h
  by_cases hw0 : w = 0
  · subst hw0; simp at h; exact h
  · simp [hw0, hmu_all (w - 1)] at h; exact h

/-! ### 3. Surjectivity of `∑_{y} ker(S_y^{sym}) = Sym_{S_m}` and Strictly Positive Perturbation -/

/-- The summation map `∑_{y=0}^{m+1} ker(S_y^{sym}) → (Orbit4 (m+1) → ℝ)` is surjective
for every `m ≥ 0` and `E > 1`, hence admits a linear right inverse. -/
theorem exists_symSuff_right_inverse (m : ℕ) {E : ℝ} (hE : 1 < E) :
    ∃ R : Fin (m + 2) → (Orbit4 (m + 1) → ℝ) →ₗ[ℝ] (Orbit4 (m + 1) → ℝ),
      (∀ y B, symSuffOp m E y (R y B) = 0) ∧
      (∀ B, ∑ y : Fin (m + 2), R y B = B) := by
  -- Show ⨆ y, LinearMap.ker (symSuffOp m E y) = ⊤ using orthogonal complement
  let K : Submodule ℝ (Orbit4 (m + 1) → ℝ) := ⨆ y : Fin (m + 2), LinearMap.ker (symSuffOp m E y)
  have hK_top : K = ⊤ := by
    by_contra hne
    -- There exists a nonzero linear functional φ vanishing on K
    obtain ⟨φ, hφ_ne, hφ_ker⟩ : ∃ φ : Module.Dual ℝ (Orbit4 (m + 1) → ℝ),
        φ ≠ 0 ∧ K ≤ LinearMap.ker φ := by
      have hlt : K < ⊤ := lt_top_iff_ne_top.mpr hne
      obtain ⟨v, _, hv⟩ := SetLike.exists_of_lt hlt
      obtain ⟨φ, hφv, hφK⟩ := Submodule.exists_le_ker_of_notMem (p := K) hv
      exact ⟨φ, fun h0 => by simp [h0] at hφv, hφK⟩
    -- Represent φ via Λ(n) = φ(e_n)
    let Λ : Orbit4 (m + 1) → ℝ := fun n => φ (Pi.single n 1)
    have hφ_eq : ∀ W : Orbit4 (m + 1) → ℝ, φ W = ∑ n : Orbit4 (m + 1), W n * Λ n := by
      intro W
      have hW : W = ∑ n : Orbit4 (m + 1), W n • Pi.single n (1 : ℝ) := by
        ext n'; simp [Pi.single_apply]
      conv_lhs => rw [hW]
      simp [map_sum, map_smul, Λ]
    -- For each y, φ vanishes on ker(symSuffOp m E y), hence Λ ∈ im((symSuffOp m E y)^T)
    have hΛ_in_im : ∀ y : Fin (m + 2), ∃ μ : Orbit4 m → ℝ, symSuffOpTranspose m E y μ = Λ := by
      intro y
      have hker_le : LinearMap.ker (symSuffOp m E y) ≤ LinearMap.ker φ :=
        le_trans (le_iSup (fun y => LinearMap.ker (symSuffOp m E y)) y) hφ_ker
      -- Factor φ through symSuffOp m E y: there is ψ : (Orbit4 m → ℝ) →ₗ[ℝ] ℝ with ψ ∘ S_y = φ
      have hfact : ∃ ψ : (Orbit4 m → ℝ) →ₗ[ℝ] ℝ, ψ.comp (symSuffOp m E y) = φ := by
        let f := symSuffOp m E y
        let ψ₀ : LinearMap.range f →ₗ[ℝ] ℝ :=
          (Submodule.liftQ (LinearMap.ker f) φ hker_le).comp
            (f.quotKerEquivRange.symm.toLinearMap)
        obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.range f)
        let proj : (Orbit4 m → ℝ) →ₗ[ℝ] LinearMap.range f :=
          Submodule.linearProjOfIsCompl (LinearMap.range f) p hp
        refine ⟨ψ₀.comp proj, ?_⟩
        apply LinearMap.ext
        intro W
        simp only [LinearMap.comp_apply]
        have hmem : f W ∈ LinearMap.range f := ⟨W, rfl⟩
        have hproj : proj (f W) = ⟨f W, hmem⟩ :=
          Submodule.linearProjOfIsCompl_apply_left hp ⟨f W, hmem⟩
        rw [hproj]
        dsimp [ψ₀]
        have hinv : f.quotKerEquivRange.symm ⟨f W, hmem⟩ = Submodule.Quotient.mk W := by
          apply f.quotKerEquivRange.injective
          simp
        rw [hinv]
        simp [Submodule.liftQ_apply]
      obtain ⟨ψ, hψ⟩ := hfact
      refine ⟨fun k => ψ (Pi.single k 1), ?_⟩
      ext n
      have hW := congrArg (fun g => g (Pi.single n 1)) hψ
      simp only [LinearMap.comp_apply] at hW
      have hψ_eq : ∀ u : Orbit4 m → ℝ, ψ u = ∑ k : Orbit4 m, u k * ψ (Pi.single k 1) := by
        intro u
        have hu : u = ∑ k : Orbit4 m, u k • Pi.single k (1 : ℝ) := by
          ext k'; simp [Pi.single_apply]
        conv_lhs => rw [hu]
        simp [map_sum, map_smul]
      rw [hψ_eq, dot_symSuffOp_eq_transpose] at hW
      simpa [Λ, Pi.single_apply] using hW
    have hΛ0 := symSuffOpTranspose_inter_eq_zero m hE Λ hΛ_in_im
    apply hφ_ne
    apply LinearMap.ext
    intro W
    rw [hφ_eq, hΛ0]
    simp
  -- Construct linear right inverse from K = ⊤ via LinearMap.exists_rightInverse_of_surjective
  let sumMap : ((y : Fin (m + 2)) → LinearMap.ker (symSuffOp m E y)) →ₗ[ℝ] (Orbit4 (m + 1) → ℝ) :=
    { toFun := fun f => ∑ y : Fin (m + 2), (f y).1
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  have hsurj : LinearMap.range sumMap = ⊤ := by
    rw [← hK_top]
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      show (∑ y : Fin (m + 2), (f y).1) ∈ K
      exact Submodule.sum_mem K fun y _ =>
        le_iSup (fun y => LinearMap.ker (symSuffOp m E y)) y (f y).2
    · rw [iSup_le_iff]
      intro y W hW
      classical
      refine ⟨fun y' => if h : y' = y then ⟨W, h ▸ hW⟩ else 0, ?_⟩
      dsimp [sumMap]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ y) h
  obtain ⟨R_pi, hR_pi⟩ := LinearMap.exists_rightInverse_of_surjective sumMap hsurj
  refine ⟨fun y =>
    { toFun := fun B => (R_pi B y).1
      map_add' := fun B₁ B₂ => by simp
      map_smul' := fun c B => by simp }, ?_, ?_⟩
  · intro y B
    exact (R_pi B y).2
  · intro B
    have := congrArg (fun g => g B) hR_pi
    simpa [sumMap] using this

/-- The `S_{m+1}`-orbit transition matrix `B_{y_1}(γ)(n) = K_geo(w_1(n), y_1) * P_X^{(γ)}(n)`. -/
noncomputable def orbitTargetB (m : ℕ) (E γ : ℝ) (y₁ : Fin (m + 2)) (n : Orbit4 (m + 1)) : ℝ :=
  kGeo (m + 1) E ⟨orbitW1 n, by have := n.2; unfold orbitW1; omega⟩ y₁ *
    ((1 - γ / 2) ^ (n.1 0 + n.1 3) * (γ / 2) ^ (n.1 1 + n.1 2))

/-- **Proposition 1 (Core Perturbation Theorem, `prop:general-m`):**
For every `m ≥ 1` (written `m' + 1`) and `E > 1`, there exists `γ_* < 1` such that for all
`γ ∈ [γ_*, 1]` and all `y₁ : Fin (m' + 2)`, there exist strictly positive `S_{m'+1}`-symmetric
orbit matrices `W_{y₁, y₂} > 0` satisfying `symSuffOp m' E y₂ W_{y₁, y₂} = 0` and
`∑_{y₂} W_{y₁, y₂} = B_{y₁}(γ)`. -/
theorem prop_general_m_positive_perturbation (m' : ℕ) {E : ℝ} (hE : 1 < E) :
    ∃ γ_star : ℝ, 0 < γ_star ∧ γ_star < 1 ∧
      ∀ γ : ℝ, γ_star ≤ γ → γ ≤ 1 →
        ∃ W : Fin (m' + 2) → Fin (m' + 2) → (Orbit4 (m' + 1) → ℝ),
          (∀ y₁ y₂ n, 0 < W y₁ y₂ n) ∧
          (∀ y₁ y₂, symSuffOp m' E y₂ (W y₁ y₂) = 0) ∧
          (∀ y₁ n, ∑ y₂ : Fin (m' + 2), W y₁ y₂ n = orbitTargetB m' E γ y₁ n) := by
  obtain ⟨R, hR_ker, hR_sum⟩ := exists_symSuff_right_inverse m' hE
  -- Product solution at γ = 1
  let W1 : Fin (m' + 2) → Fin (m' + 2) → (Orbit4 (m' + 1) → ℝ) :=
    fun y₁ y₂ n =>
      ((2 : ℝ) ^ (m' + 1))⁻¹ *
        kGeo (m' + 1) E ⟨orbitW1 n, by have := n.2; unfold orbitW1; omega⟩ y₁ *
        kGeo (m' + 1) E ⟨orbitW2 n, by have := n.2; unfold orbitW2; omega⟩ y₂
  have hW1_pos : ∀ y₁ y₂ n, 0 < W1 y₁ y₂ n := by
    intro y₁ y₂ n
    dsimp [W1]
    have h1 := kGeo_pos hE ⟨orbitW1 n, by have := n.2; unfold orbitW1; omega⟩ y₁
    have h2 := kGeo_pos hE ⟨orbitW2 n, by have := n.2; unfold orbitW2; omega⟩ y₂
    positivity
  -- W1 y₁ y₂ ∈ ker(symSuffOp m' E y₂)
  have hW1_ker : ∀ y₁ y₂, symSuffOp m' E y₂ (W1 y₁ y₂) = 0 := by
    intro y₁ y₂
    ext k
    simp only [symSuffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, W1]
    have hw1_0 : orbitW1 (orbitInc k 0) = orbitW1 k := by simp [orbitW1, orbitInc, Function.update]
    have hw1_1 : orbitW1 (orbitInc k 1) = orbitW1 k := by simp [orbitW1, orbitInc, Function.update]
    have hw1_2 : orbitW1 (orbitInc k 2) = orbitW1 k + 1 := by
      simp [orbitW1, orbitInc, Function.update]; omega
    have hw1_3 : orbitW1 (orbitInc k 3) = orbitW1 k + 1 := by
      simp [orbitW1, orbitInc, Function.update]; omega
    have hw2_0 : orbitW2 (orbitInc k 0) = orbitW2 k := by simp [orbitW2, orbitInc, Function.update]
    have hw2_1 : orbitW2 (orbitInc k 1) = orbitW2 k + 1 := by
      simp [orbitW2, orbitInc, Function.update]; omega
    have hw2_2 : orbitW2 (orbitInc k 2) = orbitW2 k := by simp [orbitW2, orbitInc, Function.update]
    have hw2_3 : orbitW2 (orbitInc k 3) = orbitW2 k + 1 := by
      simp [orbitW2, orbitInc, Function.update]; omega
    have hkb : orbitW2 k < m' + 1 := by have := k.2; unfold orbitW2; omega
    have hrat := kGeo_odds_ratio (Nat.succ_pos m') hE (orbitW2 k) hkb y₂
    -- Substitute orbitW1/orbitW2 values via Fin.ext
    have hfin1 : (⟨orbitW1 (orbitInc k 1), by have := (orbitInc k 1).2; unfold orbitW1; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW1 (orbitInc k 0), by have := (orbitInc k 0).2; unfold orbitW1; omega⟩ := by
      ext; exact hw1_1.trans hw1_0.symm
    have hfin3 : (⟨orbitW1 (orbitInc k 3), by have := (orbitInc k 3).2; unfold orbitW1; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW1 (orbitInc k 2), by have := (orbitInc k 2).2; unfold orbitW1; omega⟩ := by
      ext; exact hw1_3.trans hw1_2.symm
    have hfin2_1 : (⟨orbitW2 (orbitInc k 1), by have := (orbitInc k 1).2; unfold orbitW2; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW2 k + 1, Nat.succ_lt_succ hkb⟩ := by ext; exact hw2_1
    have hfin2_3 : (⟨orbitW2 (orbitInc k 3), by have := (orbitInc k 3).2; unfold orbitW2; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW2 k + 1, Nat.succ_lt_succ hkb⟩ := by ext; exact hw2_3
    have hfin2_0 : (⟨orbitW2 (orbitInc k 0), by have := (orbitInc k 0).2; unfold orbitW2; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW2 k, Nat.lt_succ_of_lt hkb⟩ := by ext; exact hw2_0
    have hfin2_2 : (⟨orbitW2 (orbitInc k 2), by have := (orbitInc k 2).2; unfold orbitW2; omega⟩ : Fin (m' + 2)) =
        ⟨orbitW2 k, Nat.lt_succ_of_lt hkb⟩ := by ext; exact hw2_2
    rw [hfin1, hfin3, hfin2_1, hfin2_3, hfin2_0, hfin2_2, hrat]
    ring
  -- Row sum of kGeo is 1
  have hkGeo_sum : ∀ q : Fin (m' + 2), ∑ y : Fin (m' + 2), kGeo (m' + 1) E q y = 1 := by
    intro q
    have hE0 : 0 < E := by linarith
    have hEne : E ≠ 0 := by linarith
    have hE1 : E - 1 ≠ 0 := by linarith
    have hEp : E + 1 ≠ 0 := by linarith
    -- Split sum into y = 0, y = m' + 1, and 1 ≤ y ≤ m'
    -- Sum of geometric series: (E/(E+1)) E^{-q} + (E/(E+1)) E^{-(m'+1-q)} + ((E-1)/(E+1)) ∑_{y=1}^{m'} E^{-|q-y|} = 1
    -- Split into y ≤ q and y > q via telescoping!
    have hsum_range : ∀ k : ℕ, (E - 1) * ∑ j ∈ Finset.range k, E ^ (-(j : ℤ)) =
        E - E ^ (-((k : ℤ) - 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : (E - 1) * E ^ (-(k : ℤ)) = E ^ (-(k : ℤ) + 1) - E ^ (-(k : ℤ)) := by
          rw [zpow_add₀ hEne, zpow_one]; ring
        rw [h1]
        have hz1 : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by ring
        have hz2 : -(((k + 1 : ℕ) : ℤ) - 1) = -(k : ℤ) := by push_cast; ring
        rw [hz1, hz2]; ring
    -- Evaluate ∑ y : Fin (m'+2), kGeo (m'+1) E q y by multiplying by (E + 1)
    apply mul_left_cancel₀ hEp
    rw [mul_one, Finset.mul_sum]
    have hterm : ∀ y : Fin (m' + 2),
        (E + 1) * kGeo (m' + 1) E q y =
          (if y.1 = 0 then E * E ^ (-(q.1 : ℤ))
           else if y.1 = m' + 1 then E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ))
           else (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - (y.1 : ℤ)) : ℕ) : ℤ))) := by
      intro y
      unfold kGeo
      split_ifs <;> field_simp
    simp_rw [hterm]
    -- Convert Fin (m'+2) sum to range (m'+2) sum
    rw [Fin.sum_univ_eq_sum_range (fun y =>
      if y = 0 then E * E ^ (-(q.1 : ℤ))
      else if y = m' + 1 then E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ))
      else (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - (y : ℤ)) : ℕ) : ℤ)))]
    rw [Finset.sum_range_succ, if_neg (by omega), if_pos rfl]
    rw [Finset.sum_range_succ', if_pos rfl]
    -- Remaining middle sum is ∑ i ∈ range m', (E - 1) * E^{-|q - (i+1)|}
    have hmid : ∑ i ∈ Finset.range m',
        (if i + 1 = 0 then E * E ^ (-(q.1 : ℤ))
         else if i + 1 = m' + 1 then E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ))
         else (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ))) =
        E + 1 - E * E ^ (-(q.1 : ℤ)) - E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ)) := by
      have hsimp : ∀ i ∈ Finset.range m',
          (if i + 1 = 0 then E * E ^ (-(q.1 : ℤ))
           else if i + 1 = m' + 1 then E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ))
           else (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ))) =
          (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) := by
        intro i hi
        have hi' : i < m' := Finset.mem_range.mp hi
        rw [if_neg (by omega), if_neg (by omega)]
      rw [Finset.sum_congr rfl hsimp]
      -- Split at q: cases q = 0, q = m' + 1, or 1 ≤ q ≤ m'
      by_cases hq0 : q.1 = 0
      · have hrew : ∀ i ∈ Finset.range m',
            (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
            E⁻¹ * ((E - 1) * E ^ (-(i : ℤ))) := by
          intro i _
          have h1 : Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) = i + 1 := by omega
          rw [h1]
          have hz : (-((i + 1 : ℕ) : ℤ)) = -1 + -(i : ℤ) := by push_cast; ring
          rw [hz, zpow_add₀ hEne, zpow_neg_one]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.mul_sum, hsum_range m']
        rw [hq0, Nat.sub_zero]
        have h2 : E⁻¹ * E = 1 := inv_mul_cancel₀ hEne
        have h3 : E⁻¹ * E ^ (-((m' : ℤ) - 1)) = E ^ (-((m' : ℤ))) := by
          rw [← zpow_neg_one, ← zpow_add₀ hEne]; congr 1; ring
        have h4 : E * E ^ (-((m' + 1 : ℕ) : ℤ)) = E ^ (-(m' : ℤ)) := by
          have hz : (-((m' + 1 : ℕ) : ℤ)) = -1 + -(m' : ℤ) := by push_cast; ring
          rw [hz, zpow_add₀ hEne, zpow_neg_one]; field_simp
        rw [mul_sub, h2, h3, h4]
        simp
      · by_cases hqm : q.1 = m' + 1
        · have hrew : ∀ i ∈ Finset.range m',
              (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
              E⁻¹ * ((E - 1) * E ^ (-((m' - 1 - i : ℕ) : ℤ))) := by
            intro i hi
            have hi' : i < m' := Finset.mem_range.mp hi
            have h1 : Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) = m' - i := by omega
            rw [h1]
            have hz : (-((m' - i : ℕ) : ℤ)) = -1 + -((m' - 1 - i : ℕ) : ℤ) := by omega
            rw [hz, zpow_add₀ hEne, zpow_neg_one]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.mul_sum]
          have hrev : ∑ i ∈ Finset.range m', E ^ (-((m' - 1 - i : ℕ) : ℤ)) =
              ∑ j ∈ Finset.range m', E ^ (-(j : ℤ)) := by
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < m' := Finset.mem_range.mp hi
            congr 2; omega
          rw [hrev, hsum_range m', hqm, Nat.sub_self]
          have h2 : E⁻¹ * E = 1 := inv_mul_cancel₀ hEne
          have h3 : E⁻¹ * E ^ (-((m' : ℤ) - 1)) = E ^ (-(m' : ℤ)) := by
            rw [← zpow_neg_one, ← zpow_add₀ hEne]; congr 1; ring
          have h4 : E * E ^ (-((m' + 1 : ℕ) : ℤ)) = E ^ (-(m' : ℤ)) := by
            have hz : (-((m' + 1 : ℕ) : ℤ)) = -1 + -(m' : ℤ) := by push_cast; ring
            rw [hz, zpow_add₀ hEne, zpow_neg_one]; field_simp
          rw [mul_sub, h2, h3, h4]
          simp; ring
        · -- 1 ≤ q.1 ≤ m': split range m' into range q.1 and Ico q.1 m'
          have hq_le : q.1 ≤ m' := by omega
          rw [← Finset.sum_range_add_sum_Ico _ hq_le]
          -- First part: i ∈ range q.1, |q - (i+1)| = q - 1 - i
          have hpart1 : ∑ i ∈ Finset.range q.1,
              (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
              E - E * E ^ (-(q.1 : ℤ)) := by
            have hrew : ∀ i ∈ Finset.range q.1,
                (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
                (E - 1) * E ^ (-((q.1 - 1 - i : ℕ) : ℤ)) := by
              intro i hi
              have hi' : i < q.1 := Finset.mem_range.mp hi
              have h1 : Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) = q.1 - 1 - i := by omega
              rw [h1]
            rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
            have hrev : ∑ i ∈ Finset.range q.1, E ^ (-((q.1 - 1 - i : ℕ) : ℤ)) =
                ∑ j ∈ Finset.range q.1, E ^ (-(j : ℤ)) := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i < q.1 := Finset.mem_range.mp hi
              congr 2; omega
            rw [hrev, hsum_range q.1]
            have h4 : E * E ^ (-(q.1 : ℤ)) = E ^ (-((q.1 : ℤ) - 1)) := by
              conv_lhs => arg 1; rw [← zpow_one E]
              rw [← zpow_add₀ hEne]; congr 1; ring
            rw [h4]
          -- Second part: i ∈ Ico q.1 m', shift j = i - q.1 ∈ range (m' - q.1)
          have hpart2 : ∑ i ∈ Finset.Ico q.1 m',
              (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((i + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
              1 - E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ)) := by
            rw [Finset.sum_Ico_eq_sum_range]
            have hrew : ∀ j ∈ Finset.range (m' - q.1),
                (E - 1) * E ^ (-((Int.natAbs ((q.1 : ℤ) - ((q.1 + j + 1 : ℕ) : ℤ)) : ℕ) : ℤ)) =
                E⁻¹ * ((E - 1) * E ^ (-(j : ℤ))) := by
              intro j _
              have h1 : Int.natAbs ((q.1 : ℤ) - ((q.1 + j + 1 : ℕ) : ℤ)) = j + 1 := by omega
              rw [h1]
              have hz : (-((j + 1 : ℕ) : ℤ)) = -1 + -(j : ℤ) := by push_cast; ring
              rw [hz, zpow_add₀ hEne, zpow_neg_one]; ring
            rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.mul_sum, hsum_range (m' - q.1)]
            have h2 : E⁻¹ * E = 1 := inv_mul_cancel₀ hEne
            have h3 : E⁻¹ * E ^ (-(((m' - q.1 : ℕ) : ℤ) - 1)) = E ^ (-((m' - q.1 : ℕ) : ℤ)) := by
              rw [← zpow_neg_one, ← zpow_add₀ hEne]; congr 1; ring
            have h4 : E * E ^ (-((m' + 1 - q.1 : ℕ) : ℤ)) = E ^ (-((m' - q.1 : ℕ) : ℤ)) := by
              have hz : (-((m' + 1 - q.1 : ℕ) : ℤ)) = -1 + -((m' - q.1 : ℕ) : ℤ) := by omega
              rw [hz, zpow_add₀ hEne, zpow_neg_one]; field_simp
            rw [mul_sub, h2, h3, h4]
          rw [hpart1, hpart2]; ring
    linarith
  -- Sum of W1 over y₂ equals orbitTargetB m' E 1 y₁
  have hW1_sum : ∀ y₁ n, ∑ y₂ : Fin (m' + 2), W1 y₁ y₂ n = orbitTargetB m' E 1 y₁ n := by
    intro y₁ n
    dsimp [W1, orbitTargetB]
    rw [← Finset.mul_sum, hkGeo_sum, mul_one]
    have hpow : (1 - (1 : ℝ) / 2) ^ (n.1 0 + n.1 3) * ((1 : ℝ) / 2) ^ (n.1 1 + n.1 2) =
        ((2 : ℝ) ^ (m' + 1))⁻¹ := by
      have hhalf : (1 - (1 : ℝ) / 2) = (2 : ℝ)⁻¹ := by norm_num
      have hhalf2 : ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, hhalf2, ← pow_add, inv_pow]
      congr 2
      have := n.2
      omega
    rw [hpow, mul_comm]
  -- Continuity of γ ↦ W1 y₁ y₂ n + R y₂ (B_{y₁}(γ) - B_{y₁}(1)) n at γ = 1
  let W_pert : ℝ → Fin (m' + 2) → Fin (m' + 2) → (Orbit4 (m' + 1) → ℝ) :=
    fun γ y₁ y₂ => W1 y₁ y₂ + R y₂ (orbitTargetB m' E γ y₁ - orbitTargetB m' E 1 y₁)
  have hcont : ∀ y₁ y₂ n, Continuous (fun γ : ℝ => W_pert γ y₁ y₂ n) := by
    intro y₁ y₂ n
    have hB_cont : Continuous (fun γ : ℝ => orbitTargetB m' E γ y₁ - orbitTargetB m' E 1 y₁) := by
      refine continuous_pi fun n' => Continuous.sub ?_ continuous_const
      unfold orbitTargetB
      exact continuous_const.mul
        ((continuous_const.sub (continuous_id.div_const 2)).pow _ |>.mul
         ((continuous_id.div_const 2).pow _))
    have hR_cont : Continuous (R y₂) := LinearMap.continuous_of_finiteDimensional (R y₂)
    exact continuous_const.add ((continuous_apply n).comp (hR_cont.comp hB_cont))
  -- For each (y₁, y₂, n), W_pert 1 y₁ y₂ n = W1 y₁ y₂ n > 0, so there exists δ > 0
  have hex_δ : ∀ p : Fin (m' + 2) × Fin (m' + 2) × Orbit4 (m' + 1),
      ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, |γ - 1| < δ → 0 < W_pert γ p.1 p.2.1 p.2.2 := by
    intro p
    have hval : W_pert 1 p.1 p.2.1 p.2.2 = W1 p.1 p.2.1 p.2.2 := by
      simp [W_pert]
    have hpos : 0 < W_pert 1 p.1 p.2.1 p.2.2 := by rw [hval]; exact hW1_pos p.1 p.2.1 p.2.2
    have hnhds := (hcont p.1 p.2.1 p.2.2).continuousAt.eventually (Ioi_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    exact ⟨δ, hδ, fun γ hγ => hball (by simpa [Real.dist_eq] using hγ)⟩
  choose δ hδ_pos hδ_prop using hex_δ
  let δ_min : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty δ)
  have hδ_min_pos : 0 < δ_min := by
    apply lt_min (by norm_num)
    rw [Finset.lt_inf'_iff]
    intro p _; exact hδ_pos p
  refine ⟨1 - δ_min / 2, by
    have : δ_min ≤ 1 / 2 := min_le_left _ _
    linarith, by linarith, fun γ hγ_lo hγ_hi => ?_⟩
  refine ⟨W_pert γ, ?_, ?_, ?_⟩
  · intro y₁ y₂ n
    apply hδ_prop (y₁, y₂, n) γ
    have h1 : δ_min ≤ δ (y₁, y₂, n) :=
      le_trans (min_le_right _ _) (Finset.inf'_le δ (Finset.mem_univ _))
    rw [abs_lt]
    constructor <;> linarith
  · intro y₁ y₂
    dsimp [W_pert]
    rw [map_add, hW1_ker, hR_ker, add_zero]
  · intro y₁ n
    dsimp [W_pert]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have h2 : ∑ y₂ : Fin (m' + 2), R y₂ (orbitTargetB m' E γ y₁ - orbitTargetB m' E 1 y₁) n =
        (∑ y₂ : Fin (m' + 2), R y₂ (orbitTargetB m' E γ y₁ - orbitTargetB m' E 1 y₁)) n := by
      simp [Finset.sum_apply]
    rw [hW1_sum, h2, hR_sum]
    simp

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
