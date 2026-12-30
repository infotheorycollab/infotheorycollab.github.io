import InfoTheory.PaperProofs.ShannonUnionProductAntiflag
import InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Basic Capacity, Lovász Theta, and Unbalanced Binomial Tools

Formalizes Lemma 1 (`lem:basic`(1)–(5)) and Lemma 2 (`lem:unbalanced`) of
*Tighter Bounds on the Smallest Superadditive Pair for the Shannon Capacity of Graphs*.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonUnionProductAntiflag
open InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact

/-! ## Cohomomorphisms and clique covers -/

/-- A cohomomorphism `G → H` preserves distinct non-adjacent pairs. -/
def IsCohom {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)

/-- Two graphs are cohomomorphically equivalent if cohomomorphisms exist in both directions. -/
def CohomEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  (∃ f : V → W, IsCohom G H f) ∧ (∃ g : W → V, IsCohom H G g)

/-- A graph `G` has a clique cover of size `k` if its vertices can be colored by `Fin k`
so that every color class is a clique. -/
def HasCliqueCover {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v, c u = c v → u ≠ v → G.Adj u v

theorem isCohom_of_cliqueCover {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hc : ∀ u v, c u = c v → u ≠ v → G.Adj u v) :
    IsCohom G (⊥ : SimpleGraph (Fin k)) c := by
  intro u v hne hna
  refine ⟨fun heq => hna (hc u v heq hne), ?_⟩
  simp

theorem lovaszTheta_bot (k : ℕ) [NeZero k] :
    lovaszTheta (⊥ : SimpleGraph (Fin k)) ≤ (k : ℝ) := by
  classical
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let u : Fin k → Fin k → ℝ := fun v i => if v = i then 1 else 0
  let c : Fin k → ℝ := fun _ => 1 / Real.sqrt k
  refine csInf_le (lovaszTheta_set_bddBelow _) ⟨k, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v; simp [u]
  · intro v w hvw _; simp [u, hvw]
  · simp only [c, div_pow, one_pow, Real.sq_sqrt hkpos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro v
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hkpos).ne'
    simp only [u, c, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine ⟨by simpa using hs, ?_⟩
    rw [div_pow, Real.sq_sqrt hkpos.le]
    simp

/-- Lemma 1(1): Cohomomorphism monotonicity of `Θ` and `ϑ`, plus `α ≤ Θ ≤ minrk` and `ϑ ≤ χ̄`. -/
theorem capacity_le_of_cohom {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} (hf : IsCohom G H f) :
    shannonCapacity G ≤ shannonCapacity H :=
  capacity_mono_nonadj f hf

theorem lovaszTheta_le_of_cohom {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} (hf : IsCohom G H f) :
    lovaszTheta G ≤ lovaszTheta H :=
  theta_mono_nonadj f hf

theorem capacity_eq_of_cohomEquiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : CohomEquiv G H) :
    shannonCapacity G = shannonCapacity H :=
  le_antisymm (capacity_le_of_cohom h.1.choose_spec) (capacity_le_of_cohom h.2.choose_spec)

theorem lovaszTheta_eq_of_cohomEquiv {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} (h : CohomEquiv G H) :
    lovaszTheta G = lovaszTheta H :=
  le_antisymm (lovaszTheta_le_of_cohom h.1.choose_spec) (lovaszTheta_le_of_cohom h.2.choose_spec)

theorem lovaszTheta_le_of_cliqueCover {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : HasCliqueCover G k) :
    lovaszTheta G ≤ (k : ℝ) := by
  obtain ⟨c, hc⟩ := hk
  haveI : NeZero k := ⟨by
    intro h0
    subst h0
    exact Fin.elim0 (c (Classical.arbitrary V))⟩
  exact (lovaszTheta_le_of_cohom (isCohom_of_cliqueCover hc)).trans (lovaszTheta_bot k)

theorem indep_eq_capacity_eq_theta_of_cliqueCover {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hc : HasCliqueCover G (indepNumber G)) :
    (indepNumber G : ℝ) = shannonCapacity G ∧ shannonCapacity G = lovaszTheta G := by
  have h1 : (indepNumber G : ℝ) ≤ shannonCapacity G := le_shannonCapacity G
  have h2 : shannonCapacity G ≤ lovaszTheta G := shannonCapacity_le_lovaszTheta G
  have h3 : lovaszTheta G ≤ (indepNumber G : ℝ) := lovaszTheta_le_of_cliqueCover hc
  exact ⟨by linarith, by linarith⟩

/-! ## Lemma 1(2): Lovász dual upper bound -/

/-- Direct Gram-factor dual upper bound: if `t I - Y = Bᵀ B` with `Y_ii = 1` and
`Y_ij = 1` on distinct non-edges of `G`, then `ϑ(G) ≤ t`. -/
theorem lovaszTheta_le_of_dual_gram {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (Y : Matrix V V ℝ) (t : ℝ) (ht : 0 < t)
    (hdiag : ∀ i, Y i i = 1)
    (hnonadj : ∀ i j, i ≠ j → ¬ G.Adj i j → Y i j = 1)
    {d : ℕ} (B : Fin d → V → ℝ)
    (hgram : ∀ i j, ∑ k : Fin d, B k i * B k j = (if i = j then t else 0) - Y i j) :
    lovaszTheta G ≤ t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  let u : V → Fin (d + 1) → ℝ := fun v =>
    Fin.cons (1 / Real.sqrt t) (fun k => B k v / Real.sqrt t)
  let c : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  refine csInf_le (lovaszTheta_set_bddBelow G) ⟨d + 1, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    simp only [u, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hdiag_v := hgram v v
    simp only [ite_true, hdiag v] at hdiag_v
    have hsum : ∑ k : Fin d, (B k v / Real.sqrt t) ^ 2 = (t - 1) / t := by
      calc ∑ k : Fin d, (B k v / Real.sqrt t) ^ 2
          = (∑ k : Fin d, B k v * B k v) / Real.sqrt t ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (t - 1) / t := by rw [hdiag_v, hst_sq]
    rw [hsum, div_pow, one_pow, hst_sq]
    field_simp
    ring
  · intro v w hne hna
    simp only [u, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hoff := hgram v w
    simp only [hne, ite_false, hnonadj v w hne hna, zero_sub] at hoff
    have hsum : ∑ k : Fin d, (B k v / Real.sqrt t) * (B k w / Real.sqrt t) = -1 / t := by
      calc ∑ k : Fin d, (B k v / Real.sqrt t) * (B k w / Real.sqrt t)
          = (∑ k : Fin d, B k v * B k w) / Real.sqrt t ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = -1 / t := by rw [hoff, hst_sq]
    rw [hsum]
    have h1 : (1 / Real.sqrt t) * (1 / Real.sqrt t) = 1 / t := by
      rw [← sq, div_pow, one_pow, hst_sq]
    rw [h1]
    ring
  · simp [c, Fin.sum_univ_succ]
  · intro v
    have hdot : ∑ k : Fin (d + 1), c k * u v k = 1 / Real.sqrt t := by
      simp [c, u, Fin.sum_univ_succ]
    rw [hdot]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, hst_sq, one_div_one_div]

/-- Weighted sum-of-outer-products helper for `lovaszTheta_le_of_dual_gram`. -/
theorem lovaszTheta_le_of_dual_sum_outer {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (Y : Matrix V V ℝ) (t : ℝ) (ht : 0 < t)
    (hdiag : ∀ i, Y i i = 1)
    (hnonadj : ∀ i j, i ≠ j → ¬ G.Adj i j → Y i j = 1)
    {d : ℕ} (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k) (B : Fin d → V → ℝ)
    (hgram : ∀ i j, ∑ k : Fin d, w k * (B k i * B k j) = (if i = j then t else 0) - Y i j) :
    lovaszTheta G ≤ t := by
  refine lovaszTheta_le_of_dual_gram G Y t ht hdiag hnonadj (fun k v => Real.sqrt (w k) * B k v) ?_
  intro i j
  rw [← hgram i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt (hw k)
  calc (Real.sqrt (w k) * B k i) * (Real.sqrt (w k) * B k j)
      = (Real.sqrt (w k) * Real.sqrt (w k)) * (B k i * B k j) := by ring
    _ = w k * (B k i * B k j) := by rw [hsq]

/-- Any real symmetric PSD matrix admits a Gram factorization `M i j = ∑ k, B k i * B k j`. -/
theorem posSemidef_exists_gram {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ (d : ℕ) (B : Fin d → V → ℝ), ∀ i j, ∑ k : Fin d, B k i * B k j = M i j := by
  let hH := hM.isHermitian
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let v : V → V → ℝ := fun r i => (hH.eigenvectorBasis r).ofLp i
  refine ⟨Fintype.card V, fun k i => Real.sqrt (hH.eigenvalues (e.symm k)) * v (e.symm k) i, ?_⟩
  intro i j
  have hspec := hH.spectral_theorem
  have hij : M i j = ∑ r : V, hH.eigenvalues r * (v r i * v r j) := by
    have h1 := congrFun (congrFun hspec i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, v] at h1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  rw [hij, Equiv.sum_comp e.symm (fun r : V =>
    (Real.sqrt (hH.eigenvalues r) * v r i) * (Real.sqrt (hH.eigenvalues r) * v r j))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hnn : 0 ≤ hH.eigenvalues r := hM.eigenvalues_nonneg r
  calc (Real.sqrt (hH.eigenvalues r) * v r i) * (Real.sqrt (hH.eigenvalues r) * v r j)
      = (Real.sqrt (hH.eigenvalues r) * Real.sqrt (hH.eigenvalues r)) * (v r i * v r j) := by ring
    _ = hH.eigenvalues r * (v r i * v r j) := by rw [Real.mul_self_sqrt hnn]

/-- Lemma 1(2a): General Lovász dual upper bound from `t I - Y ⪰ 0`. -/
theorem lovaszTheta_le_of_dual_psd {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (Y : Matrix V V ℝ) (t : ℝ) (ht : 0 < t)
    (hdiag : ∀ i, Y i i = 1)
    (hnonadj : ∀ i j, i ≠ j → ¬ G.Adj i j → Y i j = 1)
    (hpsd : (t • (1 : Matrix V V ℝ) - Y).PosSemidef) :
    lovaszTheta G ≤ t := by
  obtain ⟨d, B, hB⟩ := posSemidef_exists_gram hpsd
  refine lovaszTheta_le_of_dual_gram G Y t ht hdiag hnonadj B ?_
  intro i j
  simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hB i j

/-- Lemma 1(2b): Strict Lovász dual upper bound from `t I - Y ≻ 0`. -/
theorem lovaszTheta_lt_of_dual_posDef {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (Y : Matrix V V ℝ) (t : ℝ) (ht : 0 < t)
    (hdiag : ∀ i, Y i i = 1)
    (hnonadj : ∀ i j, i ≠ j → ¬ G.Adj i j → Y i j = 1)
    (hpd : (t • (1 : Matrix V V ℝ) - Y).PosDef) :
    lovaszTheta G < t := by
  let M := t • (1 : Matrix V V ℝ) - Y
  let hH := hpd.isHermitian
  have hev_pos : ∀ i : V, 0 < hH.eigenvalues i := fun i => hpd.eigenvalues_pos i
  let μ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hev_pos i
  let ε := min (μ / 2) (t / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_le_μ : ε ≤ μ := le_trans (min_le_left _ _) (by linarith)
  have ht'_pos : 0 < t - ε := by
    have : ε ≤ t / 2 := min_le_right _ _
    linarith
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let v : V → V → ℝ := fun r i => (hH.eigenvectorBasis r).ofLp i
  have hM_spec : ∀ i j : V, M i j = ∑ r : V, hH.eigenvalues r * (v r i * v r j) := by
    intro i j
    have h1 := congrFun (congrFun hH.spectral_theorem i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    simpa [M, v, mul_assoc, mul_comm, mul_left_comm] using h1
  have hU_one : ∀ i j : V, (if i = j then (1 : ℝ) else 0) = ∑ r : V, v r i * v r j := by
    intro i j
    have h1 := congrFun (congrFun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [v] using h1.symm
  have hle : lovaszTheta G ≤ t - ε := by
    refine lovaszTheta_le_of_dual_sum_outer G Y (t - ε) ht'_pos hdiag hnonadj
      (fun k => hH.eigenvalues (e.symm k) - ε) (fun k => ?_) (fun k i => v (e.symm k) i) ?_
    · have hμr : μ ≤ hH.eigenvalues (e.symm k) := Finset.inf'_le _ (Finset.mem_univ _)
      linarith
    · intro i j
      rw [Equiv.sum_comp e.symm (fun r : V => (hH.eigenvalues r - ε) * (v r i * v r j))]
      calc ∑ r : V, (hH.eigenvalues r - ε) * (v r i * v r j)
          = (∑ r : V, hH.eigenvalues r * (v r i * v r j)) - ε * (∑ r : V, v r i * v r j) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = M i j - ε * (if i = j then (1 : ℝ) else 0) := by rw [← hM_spec i j, ← hU_one i j]
        _ = (if i = j then t - ε else 0) - Y i j := by
            simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs <;> ring
  linarith

/-! ## Lemma 1(3): Lovász primal lower bound -/

/-- Weighted sum-of-outer-products PSD helper. -/
theorem posSemidef_of_sum_outer {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) {d : ℕ} (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k) (B : Fin d → V → ℝ)
    (hX : ∀ i j, X i j = ∑ k : Fin d, w k * (B k i * B k j)) :
    X.PosSemidef := by
  have hsym : X.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hX i j, hX j i]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x => ?_⟩
  have hquad : star x ⬝ᵥ (X *ᵥ x) = ∑ k : Fin d, w k * (∑ i : V, B k i * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, hX, Finset.mul_sum]
    have h1 : ∀ k : Fin d, w k * (∑ i : V, B k i * x i) ^ 2 =
        ∑ i : V, ∑ j : V, x i * (w k * (B k i * B k j) * x j) := by
      intro k
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    symm
    calc ∑ k : Fin d, ∑ i : V, ∑ j : V, x i * (w k * (B k i * B k j) * x j)
        = ∑ i : V, ∑ k : Fin d, ∑ j : V, x i * (w k * (B k i * B k j) * x j) := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, ∑ k : Fin d, x i * (w k * (B k i * B k j) * x j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, x i * ((∑ k : Fin d, w k * (B k i * B k j)) * x j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp only [Finset.sum_mul, Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

/-- Lemma 1(3): If `X ⪰ 0` has positive trace and vanishes on all edges of `G`,
then `⟨J, X⟩ / tr(X) ≤ ϑ(G)`. -/
theorem lovaszTheta_ge_of_primal_psd {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (X : Matrix V V ℝ) (hX : X.PosSemidef)
    (htr : 0 < ∑ i : V, X i i)
    (hzero : ∀ i j, G.Adj i j → X i j = 0) :
    (∑ i : V, ∑ j : V, X i j) / (∑ i : V, X i i) ≤ lovaszTheta G := by
  obtain ⟨r, B, hB⟩ := posSemidef_exists_gram hX
  have hXdiag_nonneg : ∀ i : V, 0 ≤ X i i := fun i => by
    rw [← hB i i]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  refine le_csInf (lovaszTheta_set_nonempty G) ?_
  rintro M ⟨d, u, c, hu, hc, hM⟩
  let α : V → ℝ := fun i => ∑ l : Fin d, c l * u i l
  let v : V → Fin d → ℝ := fun i l => (1 / α i) * u i l - c l
  have hv_norm : ∀ i : V, ∑ l : Fin d, v i l * v i l = 1 / (α i) ^ 2 - 1 := by
    intro i
    have hα : α i ≠ 0 := (hM i).1
    have hu1 : ∑ l : Fin d, u i l * u i l = 1 := by simpa [sq] using hu.1 i
    have hc1 : ∑ l : Fin d, c l * c l = 1 := by simpa [sq] using hc
    calc ∑ l : Fin d, ((1 / α i) * u i l - c l) * ((1 / α i) * u i l - c l)
        = (1 / α i) ^ 2 * (∑ l : Fin d, u i l * u i l) -
            2 * (1 / α i) * (∑ l : Fin d, c l * u i l) +
            (∑ l : Fin d, c l * c l) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / α i) ^ 2 * 1 - 2 * (1 / α i) * α i + 1 := by rw [hu1, hc1]
      _ = 1 / (α i) ^ 2 - 1 := by field_simp; ring
  have hv_nonadj : ∀ i j : V, i ≠ j → ¬ G.Adj i j → ∑ l : Fin d, v i l * v j l = -1 := by
    intro i j hne hna
    have hαi : α i ≠ 0 := (hM i).1
    have hαj : α j ≠ 0 := (hM j).1
    have huij : ∑ l : Fin d, u i l * u j l = 0 := hu.2 i j hne hna
    have hc1 : ∑ l : Fin d, c l * c l = 1 := by simpa [sq] using hc
    calc ∑ l : Fin d, ((1 / α i) * u i l - c l) * ((1 / α j) * u j l - c l)
        = (1 / α i) * (1 / α j) * (∑ l : Fin d, u i l * u j l) -
            (1 / α i) * (∑ l : Fin d, c l * u i l) -
            (1 / α j) * (∑ l : Fin d, c l * u j l) +
            (∑ l : Fin d, c l * c l) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / α i) * (1 / α j) * 0 - (1 / α i) * α i - (1 / α j) * α j + 1 := by
          rw [huij, hc1]
      _ = -1 := by field_simp; ring
  have hnonneg : 0 ≤ ∑ i : V, ∑ j : V, X i j * (∑ l : Fin d, v i l * v j l) := by
    have hrew : ∑ i : V, ∑ j : V, X i j * (∑ l : Fin d, v i l * v j l) =
        ∑ k : Fin r, ∑ l : Fin d, (∑ i : V, B k i * v i l) ^ 2 := by
      have hterm : ∀ i j : V,
          X i j * (∑ l : Fin d, v i l * v j l) =
            ∑ k : Fin r, ∑ l : Fin d, (B k i * v i l) * (B k j * v j l) := by
        intro i j
        rw [← hB i j, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hterm]
      calc ∑ i : V, ∑ j : V, ∑ k : Fin r, ∑ l : Fin d, (B k i * v i l) * (B k j * v j l)
          = ∑ i : V, ∑ k : Fin r, ∑ j : V, ∑ l : Fin d, (B k i * v i l) * (B k j * v j l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin r, ∑ i : V, ∑ j : V, ∑ l : Fin d, (B k i * v i l) * (B k j * v j l) :=
            Finset.sum_comm
        _ = ∑ k : Fin r, ∑ i : V, ∑ l : Fin d, ∑ j : V, (B k i * v i l) * (B k j * v j l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin r, ∑ l : Fin d, ∑ i : V, ∑ j : V, (B k i * v i l) * (B k j * v j l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin r, ∑ l : Fin d, (∑ i : V, B k i * v i l) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [sq, Finset.sum_mul_sum]
    rw [hrew]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hupper : ∑ i : V, ∑ j : V, X i j * (∑ l : Fin d, v i l * v j l) ≤
      M * (∑ i : V, X i i) - ∑ i : V, ∑ j : V, X i j := by
    have hbound : ∀ i j : V,
        X i j * (∑ l : Fin d, v i l * v j l) ≤
          (if i = j then M * X i i else 0) - X i j := by
      intro i j
      by_cases hij : i = j
      · subst j
        simp only [ite_true, hv_norm i]
        have hMi : 1 / (α i) ^ 2 ≤ M := (hM i).2
        nlinarith [hXdiag_nonneg i]
      · simp only [hij, ite_false, zero_sub]
        by_cases hadj : G.Adj i j
        · rw [hzero i j hadj]; simp
        · rw [hv_nonadj i j hij hadj]; linarith
    calc ∑ i : V, ∑ j : V, X i j * (∑ l : Fin d, v i l * v j l)
        ≤ ∑ i : V, ∑ j : V, ((if i = j then M * X i i else 0) - X i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
      _ = (∑ i : V, ∑ j : V, if i = j then M * X i i else 0) - ∑ i : V, ∑ j : V, X i j := by
          simp [Finset.sum_sub_distrib]
      _ = M * (∑ i : V, X i i) - ∑ i : V, ∑ j : V, X i j := by
          simp [Finset.mul_sum]
  rw [div_le_iff₀ htr]
  linarith

/-! ## Lemma 1(4): Complement product and disjoint union for `ϑ` -/

/-- Lemma 1(4a): `ϑ(G) · ϑ(Gᶜ) ≥ |V(G)|`. -/
theorem lovaszTheta_mul_compl_ge_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ lovaszTheta G * lovaszTheta Gᶜ := by
  have hpair : ∀ M1 ∈ { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep G d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      ∀ M2 ∈ { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep Gᶜ d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      (Fintype.card V : ℝ) ≤ M1 * M2 := by
    rintro M1 ⟨d1, u, c, hu, hc, hM1⟩ M2 ⟨d2, v, d, hv, hd, hM2⟩
    let U : V → Fin (d1 * d2) → ℝ := fun x j =>
      u x (finProdFinEquiv.symm j).1 * v x (finProdFinEquiv.symm j).2
    let C : Fin (d1 * d2) → ℝ := fun j =>
      c (finProdFinEquiv.symm j).1 * d (finProdFinEquiv.symm j).2
    have hUU : ∀ x y, ∑ j, U x j * U y j =
        (∑ i, u x i * u y i) * (∑ k, v x k * v y k) := fun x y =>
      sum_tensor_mul (u x) (u y) (v x) (v y)
    have hCU : ∀ x, ∑ j, C j * U x j = (∑ i, c i * u x i) * (∑ k, d k * v x k) := fun x =>
      sum_tensor_mul c (u x) d (v x)
    have hCC : ∑ j, C j ^ 2 = 1 := by
      have : (∑ j, C j ^ 2) = ∑ j, C j * C j := Finset.sum_congr rfl fun j _ => sq _
      rw [this, sum_tensor_mul c c d d]
      simp only [← sq]
      rw [hc, hd, one_mul]
    have hb := bessel_sum_sq_le Finset.univ U C
      (fun x _ => by
        rw [show (∑ j, U x j ^ 2) = ∑ j, U x j * U x j by simp only [sq], hUU]
        simp only [← sq]
        rw [hu.1 x, hv.1 x, one_mul])
      (fun x _ y _ hxy => by
        rw [hUU]
        by_cases hadj : G.Adj x y
        · rw [hv.2 x y hxy (fun h => h.2 hadj), mul_zero]
        · rw [hu.2 x y hxy hadj, zero_mul])
    rw [hCC] at hb
    simp only [hCU, mul_pow] at hb
    have hM1_pos : 0 < M1 := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (by have := (hM1 v0).1; positivity) (hM1 v0).2
    have hM2_pos : 0 < M2 := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (by have := (hM2 v0).1; positivity) (hM2 v0).2
    have hterm : ∀ x : V, (1 : ℝ) ≤ (M1 * M2) * ((∑ i, c i * u x i) ^ 2 * (∑ k, d k * v x k) ^ 2) := by
      intro x
      have h1 : 1 ≤ M1 * (∑ i, c i * u x i) ^ 2 := by
        have hpos : 0 < (∑ i, c i * u x i) ^ 2 := by have := (hM1 x).1; positivity
        exact (div_le_iff₀ hpos).mp (hM1 x).2
      have h2 : 1 ≤ M2 * (∑ k, d k * v x k) ^ 2 := by
        have hpos : 0 < (∑ k, d k * v x k) ^ 2 := by have := (hM2 x).1; positivity
        exact (div_le_iff₀ hpos).mp (hM2 x).2
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (M1 * (∑ i, c i * u x i) ^ 2) * (M2 * (∑ k, d k * v x k) ^ 2) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
        _ = (M1 * M2) * ((∑ i, c i * u x i) ^ 2 * (∑ k, d k * v x k) ^ 2) := by ring
    calc (Fintype.card V : ℝ) = ∑ _x : V, (1 : ℝ) := by simp
      _ ≤ ∑ x : V, (M1 * M2) * ((∑ i, c i * u x i) ^ 2 * (∑ k, d k * v x k) ^ 2) :=
        Finset.sum_le_sum fun x _ => hterm x
      _ = (M1 * M2) * ∑ x : V, (∑ i, c i * u x i) ^ 2 * (∑ k, d k * v x k) ^ 2 := by
        rw [← Finset.mul_sum]
      _ ≤ (M1 * M2) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M1 * M2 := mul_one _
  have h1 : ∀ M2 ∈ { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep Gᶜ d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      (Fintype.card V : ℝ) / M2 ≤ lovaszTheta G := by
    intro M2 hM2
    have hM2_pos : 0 < M2 := by
      rcases hM2 with ⟨d2, v, d, _, _, hM2'⟩
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (by have := (hM2' v0).1; positivity) (hM2' v0).2
    refine le_csInf (lovaszTheta_set_nonempty G) fun M1 hM1 => ?_
    rw [div_le_iff₀ hM2_pos]
    exact hpair M1 hM1 M2 hM2
  have hG_pos : 0 < lovaszTheta G :=
    lt_of_lt_of_le (by exact_mod_cast (one_le_indepNumber G)) (indepNumber_le_lovaszTheta G)
  rw [← div_le_iff₀' hG_pos]
  refine le_csInf (lovaszTheta_set_nonempty Gᶜ) fun M2 hM2 => ?_
  have hM2_pos : 0 < M2 := by
    rcases hM2 with ⟨d2, v, d, _, _, hM2'⟩
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (by have := (hM2' v0).1; positivity) (hM2' v0).2
  have hle := h1 M2 hM2
  rw [div_le_iff₀ hM2_pos] at hle
  rw [div_le_iff₀' hG_pos]
  linarith

/-- Lemma 1(4b): `ϑ(G ⊔ H) ≤ ϑ(G) + ϑ(H)`. -/
theorem lovaszTheta_disjointUnion_le {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta (disjointUnionGraph G H) ≤ lovaszTheta G + lovaszTheta H := by
  have hpair : ∀ M1 ∈ { t : ℝ | ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep G d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : V, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      ∀ M2 ∈ { t : ℝ | ∃ (d : ℕ) (u : W → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep H d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : W, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      lovaszTheta (disjointUnionGraph G H) ≤ M1 + M2 := by
    rintro M1 ⟨d1, u, c, hu, hc, hM1⟩ M2 ⟨d2, v, d, hv, hd, hM2⟩
    have hM1_pos : 0 < M1 := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (by have := (hM1 v0).1; positivity) (hM1 v0).2
    have hM2_pos : 0 < M2 := by
      obtain ⟨w0⟩ := ‹Nonempty W›
      exact lt_of_lt_of_le (by have := (hM2 w0).1; positivity) (hM2 w0).2
    have hS_pos : 0 < M1 + M2 := by linarith
    let α := Real.sqrt (M1 / (M1 + M2))
    let β := Real.sqrt (M2 / (M1 + M2))
    have hα_sq : α ^ 2 = M1 / (M1 + M2) := Real.sq_sqrt (by positivity)
    have hβ_sq : β ^ 2 = M2 / (M1 + M2) := Real.sq_sqrt (by positivity)
    have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
    have hβ_pos : 0 < β := Real.sqrt_pos.2 (by positivity)
    let U : V ⊕ W → Fin (d1 + d2) → ℝ := fun x =>
      Sum.elim (fun a => Fin.append (u a) (fun _ => 0))
               (fun b => Fin.append (fun _ => 0) (v b)) x
    let C : Fin (d1 + d2) → ℝ := Fin.append (fun i => α * c i) (fun j => β * d j)
    refine csInf_le (lovaszTheta_set_bddBelow _) ⟨d1 + d2, U, C, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x
      cases x with
      | inl a =>
        simp only [U, Sum.elim_inl, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
          zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
        exact hu.1 a
      | inr b =>
        simp only [U, Sum.elim_inr, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
          zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
        exact hv.1 b
    · intro x y hne hna
      cases x with
      | inl a =>
        cases y with
        | inl a' =>
          simp only [U, Sum.elim_inl, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
            mul_zero, Finset.sum_const_zero, add_zero]
          exact hu.2 a a' (fun h => hne (congrArg Sum.inl h)) hna
        | inr b =>
          simp [U, Fin.sum_univ_add]
      | inr b =>
        cases y with
        | inl a =>
          simp [U, Fin.sum_univ_add]
        | inr b' =>
          simp only [U, Sum.elim_inr, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
            mul_zero, Finset.sum_const_zero, zero_add]
          exact hv.2 b b' (fun h => hne (congrArg Sum.inr h)) hna
    · simp only [C, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_pow,
        ← Finset.mul_sum, hc, hd, mul_one, hα_sq, hβ_sq]
      field_simp
    · intro x
      cases x with
      | inl a =>
        have hdot : ∑ k : Fin (d1 + d2), C k * U (Sum.inl a) k = α * ∑ i, c i * u a i := by
          simp only [C, U, Sum.elim_inl, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
            mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdot]
        refine ⟨mul_ne_zero hα_pos.ne' (hM1 a).1, ?_⟩
        rw [mul_pow, hα_sq]
        have h1 := (hM1 a).2
        have hpos : 0 < (∑ i, c i * u a i) ^ 2 := by have := (hM1 a).1; positivity
        rw [div_le_iff₀ hpos] at h1
        rw [div_le_iff₀ (by positivity)]
        have h2 : 1 ≤ M1 / (M1 + M2) * (M1 + M2) * (∑ i, c i * u a i) ^ 2 := by
          rw [div_mul_cancel₀ M1 hS_pos.ne']; exact h1
        linarith
      | inr b =>
        have hdot : ∑ k : Fin (d1 + d2), C k * U (Sum.inr b) k = β * ∑ j, d j * v b j := by
          simp only [C, U, Sum.elim_inr, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
            mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot]
        refine ⟨mul_ne_zero hβ_pos.ne' (hM2 b).1, ?_⟩
        rw [mul_pow, hβ_sq]
        have h2 := (hM2 b).2
        have hpos : 0 < (∑ j, d j * v b j) ^ 2 := by have := (hM2 b).1; positivity
        rw [div_le_iff₀ hpos] at h2
        rw [div_le_iff₀ (by positivity)]
        have h3 : 1 ≤ M2 / (M1 + M2) * (M1 + M2) * (∑ j, d j * v b j) ^ 2 := by
          rw [div_mul_cancel₀ M2 hS_pos.ne']; exact h2
        linarith
  have h1 : ∀ M2 ∈ { t : ℝ | ∃ (d : ℕ) (u : W → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep H d u ∧ (∑ i : Fin d, (c i) ^ 2 = 1) ∧
      (∀ v : W, (∑ i : Fin d, c i * u v i) ≠ 0 ∧ 1 / (∑ i : Fin d, c i * u v i) ^ 2 ≤ t) },
      lovaszTheta (disjointUnionGraph G H) - M2 ≤ lovaszTheta G := by
    intro M2 hM2
    refine le_csInf (lovaszTheta_set_nonempty G) fun M1 hM1 => ?_
    linarith [hpair M1 hM1 M2 hM2]
  have h2 : lovaszTheta (disjointUnionGraph G H) - lovaszTheta G ≤ lovaszTheta H := by
    refine le_csInf (lovaszTheta_set_nonempty H) fun M2 hM2 => ?_
    linarith [h1 M2 hM2]
  linarith

/-! ## Lemma 1(5): Shannon's clique-cover additivity -/

private theorem indep_strongPower_disjointUnion_bot_le {W : Type*} [Fintype W] [Nonempty W]
    (a : ℕ) [NeZero a] (H : SimpleGraph W) (k : ℕ) :
    (indepNumber (strongPower (disjointUnionGraph (⊥ : SimpleGraph (Fin a)) H) k) : ℝ) ≤
      ((a : ℝ) + shannonCapacity H) ^ k := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber
    (strongPower (disjointUnionGraph (⊥ : SimpleGraph (Fin a)) H) k)
  let a0 : Fin a := ⟨0, NeZero.pos a⟩
  let w0 : W := Classical.arbitrary W
  let pat (x : Fin k → Fin a ⊕ W) (i : Fin k) : Bool := (x i).isRight
  have hfiber (t : Fin k → Bool) :
      ((S.filter (fun x => pat x = t)).card : ℝ) ≤
        (a : ℝ) ^ Fintype.card {i : Fin k // t i = false} *
          shannonCapacity H ^ Fintype.card {i : Fin k // t i = true} := by
    let L := {i : Fin k // t i = false}
    let R := {i : Fin k // t i = true}
    let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
    let F := S.filter (fun x => pat x = t)
    let leftMap (x : Fin k → Fin a ⊕ W) (i : L) : Fin a := Sum.elim id (fun _ => a0) (x i.1)
    let rightMap (x : Fin k → Fin a ⊕ W) (j : Fin (Fintype.card R)) : W :=
      Sum.elim (fun _ => w0) id (x (eR.symm j).1)
    have hslice (u : L → Fin a) :
        (F.filter (fun x => leftMap x = u)).card ≤
          indepNumber (strongPower H (Fintype.card R)) := by
      let sl := F.filter (fun x => leftMap x = u)
      have hinj : Set.InjOn rightMap (sl : Set (Fin k → Fin a ⊕ W)) := by
        intro x hx y hy hxy
        have hpx : pat x = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hpy : pat y = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        have hlu : leftMap x = leftMap y :=
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        funext i
        cases ht : t i with
        | false =>
          have hli := congrFun hlu ⟨i, ht⟩
          cases hxi : x i <;> cases hyi : y i
          · simp only [leftMap, hxi, hyi, Sum.elim_inl, id_eq] at hli; rw [hli]
          · exfalso; have := congrFun hpy i; simp [pat, hyi, ht] at this
          · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
          · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
        | true =>
          let j := eR ⟨i, ht⟩
          have hri := congrFun hxy j
          have hej : (eR.symm j).1 = i := by simp [j]
          cases hxi : x i <;> cases hyi : y i
          · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
          · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
          · exfalso; have := congrFun hpy i; simp [pat, hyi, ht] at this
          · simp only [rightMap, hej, hxi, hyi, Sum.elim_inr, id_eq] at hri; rw [hri]
      rw [← Finset.card_image_of_injOn hinj]
      apply card_le_indepNumber
      intro w1 hw1 w2 hw2 hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw2
      have hne : x ≠ y := fun he => hadj.1 (congrArg rightMap he)
      refine hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 ⟨hne, fun i => ?_⟩
      have hpx : pat x = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hpy : pat y = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hlu : leftMap x = leftMap y :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      cases ht : t i with
      | false =>
        left
        have hli := congrFun hlu ⟨i, ht⟩
        cases hxi : x i <;> cases hyi : y i
        · simp only [leftMap, hxi, hyi, Sum.elim_inl, id_eq] at hli; rw [hli]
        · exfalso; have := congrFun hpy i; simp [pat, hyi, ht] at this
        · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
        · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
      | true =>
        let j := eR ⟨i, ht⟩
        have hej : (eR.symm j).1 = i := by simp [j]
        have hj := hadj.2 j
        cases hxi : x i <;> cases hyi : y i
        · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
        · exfalso; have := congrFun hpx i; simp [pat, hxi, ht] at this
        · exfalso; have := congrFun hpy i; simp [pat, hyi, ht] at this
        · simp only [rightMap, hej, hxi, hyi, Sum.elim_inr, id_eq] at hj
          rcases hj with heq | ha
          · exact Or.inl (congrArg Sum.inr heq)
          · exact Or.inr ha
    have hFcard : F.card ≤ a ^ Fintype.card L * indepNumber (strongPower H (Fintype.card R)) := by
      have hpart : F.card = ∑ u : L → Fin a, (F.filter (fun x => leftMap x = u)).card :=
        Finset.card_eq_sum_card_fiberwise (f := leftMap) (by intro x _; exact Finset.mem_univ _)
      rw [hpart]
      calc ∑ u : L → Fin a, (F.filter (fun x => leftMap x = u)).card
          ≤ ∑ _u : L → Fin a, indepNumber (strongPower H (Fintype.card R)) :=
            Finset.sum_le_sum fun u _ => hslice u
        _ = Fintype.card (L → Fin a) * indepNumber (strongPower H (Fintype.card R)) := by
            simp [Finset.sum_const]
        _ = a ^ Fintype.card L * indepNumber (strongPower H (Fintype.card R)) := by
            simp [Fintype.card_fun]
    calc (F.card : ℝ) ≤ (a : ℝ) ^ Fintype.card L * (indepNumber (strongPower H (Fintype.card R)) : ℝ) := by
          exact_mod_cast hFcard
      _ ≤ (a : ℝ) ^ Fintype.card L * shannonCapacity H ^ Fintype.card R := by
          exact mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow H _) (by positivity)
  have hSsum : S.card = ∑ t : Fin k → Bool, (S.filter (fun x => pat x = t)).card :=
    Finset.card_eq_sum_card_fiberwise (f := pat) (by intro x _; exact Finset.mem_univ _)
  rw [← hSc, hSsum, Nat.cast_sum]
  calc ∑ t : Fin k → Bool, ((S.filter (fun x => pat x = t)).card : ℝ)
      ≤ ∑ t : Fin k → Bool,
          (a : ℝ) ^ Fintype.card {i : Fin k // t i = false} *
            shannonCapacity H ^ Fintype.card {i : Fin k // t i = true} :=
        Finset.sum_le_sum fun t _ => hfiber t
    _ = ((a : ℝ) + shannonCapacity H) ^ k := by
        let w : Bool → ℝ := fun b => if b then shannonCapacity H else (a : ℝ)
        have hterm (t : Fin k → Bool) :
            (a : ℝ) ^ Fintype.card {i : Fin k // t i = false} *
              shannonCapacity H ^ Fintype.card {i : Fin k // t i = true} =
              ∏ i : Fin k, w (t i) := by
          have h1 : (a : ℝ) ^ Fintype.card {i : Fin k // t i = false} =
              ∏ i ∈ Finset.univ.filter (fun i : Fin k => t i = false), w (t i) := by
            rw [Fintype.card_subtype, ← Finset.prod_const]
            refine Finset.prod_congr rfl fun i hi => ?_
            simp [w, (Finset.mem_filter.mp hi).2]
          have h2 : shannonCapacity H ^ Fintype.card {i : Fin k // t i = true} =
              ∏ i ∈ Finset.univ.filter (fun i : Fin k => t i = true), w (t i) := by
            rw [Fintype.card_subtype, ← Finset.prod_const]
            refine Finset.prod_congr rfl fun i hi => ?_
            simp [w, (Finset.mem_filter.mp hi).2]
          rw [h1, h2, ← Finset.prod_union]
          · congr 1; ext i; cases t i <;> simp
          · rw [Finset.disjoint_left]
            intro i hi1 hi2
            have := (Finset.mem_filter.mp hi1).2
            have := (Finset.mem_filter.mp hi2).2
            simp_all
        simp_rw [hterm]
        have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
          (fun _ b => w b)
        rw [Fintype.piFinset_univ] at h
        simpa [w, add_comm] using h.symm

/-- Lemma 1(5): Shannon's clique-cover additivity. If `α(G) = χ̄(G)`, then
`Θ(G ⊔ H) = Θ(G) + Θ(H)`. -/
theorem shannonCapacity_disjointUnion_of_cliqueCover {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hc : HasCliqueCover G (indepNumber G)) :
    shannonCapacity (disjointUnionGraph G H) = shannonCapacity G + shannonCapacity H := by
  have hGeq : (indepNumber G : ℝ) = shannonCapacity G :=
    (indep_eq_capacity_eq_theta_of_cliqueCover hc).1
  haveI : NeZero (indepNumber G) := ⟨Nat.ne_of_gt (one_le_indepNumber G)⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hcc⟩ := hc
    let f : V ⊕ W → Fin (indepNumber G) ⊕ W := Sum.map c id
    have hf : IsCohom (disjointUnionGraph G H)
        (disjointUnionGraph (⊥ : SimpleGraph (Fin (indepNumber G))) H) f := by
      intro x y hne hna
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          have huv := isCohom_of_cliqueCover hcc u v (fun h => hne (congrArg Sum.inl h)) hna
          exact ⟨fun h => huv.1 (Sum.inl.inj h), by simpa [f, disjointUnionGraph] using huv.2⟩
        | inr w =>
          exact ⟨Sum.inl_ne_inr, by simp [f, disjointUnionGraph]⟩
      | inr w =>
        cases y with
        | inl u =>
          exact ⟨Sum.inr_ne_inl, by simp [f, disjointUnionGraph]⟩
        | inr w' =>
          exact ⟨fun h => hne (congrArg Sum.inr (Sum.inr.inj h)), hna⟩
    calc shannonCapacity (disjointUnionGraph G H)
        ≤ shannonCapacity (disjointUnionGraph (⊥ : SimpleGraph (Fin (indepNumber G))) H) :=
          capacity_le_of_cohom hf
      _ ≤ (indepNumber G : ℝ) + shannonCapacity H := by
          apply capacity_le_of_power_bound _ (add_nonneg (Nat.cast_nonneg _) (shannonCapacity_nonneg H))
          intro k _
          exact indep_strongPower_disjointUnion_bot_le (indepNumber G) H k
      _ = shannonCapacity G + shannonCapacity H := by rw [hGeq]
  · rw [← hGeq]
    exact union_capacity_ge_indep_add G H

/-! ## Lemma 2: Unbalanced Binomial Lower Bound -/

universe u

private def pairVertex {V W : Type u} : Bool → Type u
  | false => V
  | true => W

private def pairGraph {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ b : Bool, SimpleGraph (pairVertex (V := V) (W := W) b)
  | false => G
  | true => H

private def pairFamilyUnionIso {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    familyUnion (pairGraph G H) ≃g disjointUnionGraph G H := by
  let e : (Σ b : Bool, pairVertex (V := V) (W := W) b) ≃ V ⊕ W :=
    { toFun := fun ⟨b, x⟩ => match b, x with
        | false, x => Sum.inl x
        | true, y => Sum.inr y
      invFun := fun s => match s with
        | Sum.inl x => ⟨false, x⟩
        | Sum.inr y => ⟨true, y⟩
      left_inv := by rintro ⟨b, x⟩; cases b <;> rfl
      right_inv := by rintro (x | y) <;> rfl }
  refine ⟨e, ?_⟩
  rintro ⟨b1, x⟩ ⟨b2, y⟩
  cases b1 <;> cases b2 <;> simp [e, familyUnion, disjointUnionGraph, pairGraph]

@[instance_reducible]
private def pairVertexFintype {V W : Type u} [hV : Fintype V] [hW : Fintype W] :
    ∀ b : Bool, Fintype (pairVertex (V := V) (W := W) b)
  | false => hV
  | true => hW

private def pairFamilyProductIso {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    familyProduct (pairGraph G H) ≃g strongProd G H := by
  let e : (∀ b : Bool, pairVertex (V := V) (W := W) b) ≃ V × W :=
    { toFun := fun f => (f false, f true)
      invFun := fun p b => match b with
        | false => p.1
        | true => p.2
      left_inv := fun f => by funext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine ⟨e, ?_⟩
  intro x y
  simp only [familyProduct, strongProd, ne_eq, Bool.forall_bool, pairGraph, e.injective.ne_iff]
  dsimp [e]
  tauto

/-- Lemma 2 (`lem:unbalanced`): If `1 ≤ P ≤ α(G ⊠ H)` and `P ≤ Θ(G)²`, then
`Θ(G ⊔ H) ≥ Θ(G) + P / Θ(G)`. Derived as the `m = 2` specialization of `water_filling_union_lower`. -/
theorem unbalanced_binomial_lower {V W : Type u} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {P : ℝ} (hP1 : 1 ≤ P) (hPind : P ≤ (indepNumber (strongProd G H) : ℝ))
    (hPsq : P ≤ shannonCapacity G ^ 2) :
    shannonCapacity G + P / shannonCapacity G ≤ shannonCapacity (disjointUnionGraph G H) := by
  letI : ∀ b : Bool, Fintype (pairVertex (V := V) (W := W) b) := pairVertexFintype
  have : ∀ b : Bool, Nonempty (pairVertex (V := V) (W := W) b) := fun b => by
    cases b <;> dsimp [pairVertex] <;> infer_instance
  let GF := pairGraph G H
  have hUeq : shannonCapacity (familyUnion GF) = shannonCapacity (disjointUnionGraph G H) :=
    capacity_relabel (pairFamilyUnionIso G H)
  have hPeq : shannonCapacity (familyProduct GF) = shannonCapacity (strongProd G H) :=
    capacity_relabel (pairFamilyProductIso G H)
  obtain ⟨t, _, hprod, hlower, _⟩ := union_product_water_filling GF
    (max (shannonCapacity G) (shannonCapacity H))
    (fun b => by cases b; exact le_max_left _ _; exact le_max_right _ _)
  rw [Fintype.prod_bool] at hprod
  rw [Fintype.sum_bool, hUeq] at hlower
  rw [hPeq] at hprod
  have hprod' : max (shannonCapacity G) t * max (shannonCapacity H) t =
      shannonCapacity (strongProd G H) := by
    rw [mul_comm]
    exact hprod
  have hlower' : max (shannonCapacity G) t + max (shannonCapacity H) t ≤
      shannonCapacity (disjointUnionGraph G H) := by
    rw [add_comm]
    exact hlower
  have hGpos : 0 < shannonCapacity G := zero_lt_one.trans_le (one_le_shannonCapacity G)
  have hPcap : P ≤ shannonCapacity (strongProd G H) := hPind.trans (le_shannonCapacity _)
  let x := max (shannonCapacity G) t
  have hx_ge : shannonCapacity G ≤ x := le_max_left _ _
  have hx_pos : 0 < x := hGpos.trans_le hx_ge
  have hy_ge : P / x ≤ max (shannonCapacity H) t := by
    rw [div_le_iff₀' hx_pos]
    exact hPcap.trans_eq hprod'.symm
  have hmono : shannonCapacity G + P / shannonCapacity G ≤ x + P / x := by
    have hdiff : (x + P / x) - (shannonCapacity G + P / shannonCapacity G) =
        (x - shannonCapacity G) * (x * shannonCapacity G - P) / (x * shannonCapacity G) := by
      field_simp
      ring
    have hprod_ge : P ≤ x * shannonCapacity G := by nlinarith
    have hnum_nn : 0 ≤ (x - shannonCapacity G) * (x * shannonCapacity G - P) :=
      mul_nonneg (by linarith) (by linarith)
    have hden_pos : 0 < x * shannonCapacity G := mul_pos hx_pos hGpos
    have h0 : 0 ≤ (x + P / x) - (shannonCapacity G + P / shannonCapacity G) := by
      rw [hdiff]
      exact div_nonneg hnum_nn hden_pos.le
    linarith
  linarith

/-- Corollary of Lemma 2: if `1 ≤ a ≤ α(G)` and `1 ≤ P ≤ min(α(G ⊠ H), a²)`, then
`a + P / a ≤ Θ(G ⊔ H)`. -/
theorem unbalanced_binomial_lower_of_indep {V W : Type u} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {a P : ℝ} (ha1 : 1 ≤ a) (haind : a ≤ (indepNumber G : ℝ))
    (hP1 : 1 ≤ P) (hPind : P ≤ (indepNumber (strongProd G H) : ℝ))
    (hPsq : P ≤ a ^ 2) :
    a + P / a ≤ shannonCapacity (disjointUnionGraph G H) := by
  have haG : a ≤ shannonCapacity G := haind.trans (le_shannonCapacity G)
  have hPsqG : P ≤ shannonCapacity G ^ 2 := by nlinarith
  have hmain := unbalanced_binomial_lower G H hP1 hPind hPsqG
  have hapos : 0 < a := by linarith
  have hGpos : 0 < shannonCapacity G := hapos.trans_le haG
  have hmono : a + P / a ≤ shannonCapacity G + P / shannonCapacity G := by
    have hdiff : (shannonCapacity G + P / shannonCapacity G) - (a + P / a) =
        (shannonCapacity G - a) * (shannonCapacity G * a - P) / (shannonCapacity G * a) := by
      field_simp
      ring
    have hnum_nn : 0 ≤ (shannonCapacity G - a) * (shannonCapacity G * a - P) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hden_pos : 0 < shannonCapacity G * a := mul_pos hGpos hapos
    have h0 : 0 ≤ (shannonCapacity G + P / shannonCapacity G) - (a + P / a) := by
      rw [hdiff]
      exact div_nonneg hnum_nn hden_pos.le
    linarith
  exact hmono.trans hmain

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
