import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Kneser
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.KneserSpectrumFiltration

/-! The Kneser adjacency spectrum in the proof of Theorem 13 of Lovász (1979). -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open scoped Classical

private theorem adj_iff_disjoint {n k : ℕ} (hk : 0 < k) (x y : KneserVertices n k) :
    (kneserGraph n k).Adj x y ↔ Disjoint x.val y.val := by
  refine ⟨And.right, fun hd => ⟨?_, hd⟩⟩
  intro h
  subst y
  have hEmpty : x.val = ∅ := disjoint_self.mp hd
  have hcard := congrArg Finset.card hEmpty
  rw [x.property, Finset.card_empty] at hcard
  omega

private theorem card_neighbors_containing {n k : ℕ} (hk : 0 < k)
    (x : KneserVertices n k) (T : Finset (Fin n)) (hTk : T.card ≤ k) (hT : Disjoint T x.val) :
    (Finset.univ.filter fun y => (kneserGraph n k).Adj x y ∧ T ⊆ y.val).card =
      (n - k - T.card).choose (k - T.card) := by
  let s := Finset.univ.filter fun y => (kneserGraph n k).Adj x y ∧ T ⊆ y.val
  let t := (x.valᶜ.powersetCard k).filter (T ⊆ ·)
  have h := Finset.subset_compl_iff_disjoint_left.mpr hT.symm
  have hcount : s.card = t.card := by
    refine Finset.card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro y hy
      obtain ⟨hxy, hTy⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_left.mpr ((adj_iff_disjoint hk x y).mp hxy),
          y.property⟩, hTy⟩
    · intro U hU
      obtain ⟨hUx, hUk⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1
      let y : KneserVertices n k := ⟨U, hUk⟩
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, (Finset.mem_filter.mp hU).2⟩, rfl⟩
      exact (adj_iff_disjoint hk x y).mpr (Finset.subset_compl_iff_disjoint_left.mp hUx)
  rw [hcount]
  dsimp [t]
  rw [Finset.card_filter_powersetCard_subset T x.valᶜ k h hTk, Finset.card_compl, x.property]
  simp

/-- Subset incidence vectors on the Kneser vertex space. -/
private noncomputable def incidence {n k : ℕ} (T : Finset (Fin n)) (x : KneserVertices n k) : ℝ :=
  if T ⊆ x.val then 1 else 0

private noncomputable def kneserScalar (n k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ((n - k - j).choose (k - j) : ℝ)

private theorem adjacency_incidence_apply {n k : ℕ} (hk : 0 < k)
    (T : Finset (Fin n)) (hTk : T.card ≤ k) (x : KneserVertices n k) :
    ((kneserGraph n k).adjMatrix ℝ).mulVec (incidence T) x =
      ((n - k - T.card).choose (k - T.card) : ℝ) * (if Disjoint T x.val then 1 else 0) := by
  let G := kneserGraph n k
  have hproduct (y : KneserVertices n k) :
      (if G.Adj x y then (1 : ℝ) else 0) * (if T ⊆ y.val then 1 else 0) =
        (if G.Adj x y ∧ T ⊆ y.val then 1 else 0) := by
    by_cases hxy : G.Adj x y <;> by_cases hTy : T ⊆ y.val <;> simp [hxy, hTy]
  have hsum : (G.adjMatrix ℝ).mulVec (incidence T) x =
      ((Finset.univ.filter fun y => G.Adj x y ∧ T ⊆ y.val).card : ℝ) := by
    unfold Matrix.mulVec dotProduct
    simp only [SimpleGraph.adjMatrix_apply, incidence, hproduct, ← Finset.sum_filter]
    simp
  change (G.adjMatrix ℝ).mulVec (incidence T) x = _
  rw [hsum]
  by_cases hDis : Disjoint T x.val
  · rw [if_pos hDis, mul_one, card_neighbors_containing hk x T hTk hDis]
  · have hEmpty : (Finset.univ.filter fun y => G.Adj x y ∧ T ⊆ y.val) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun y _ hy => ?_
      have hxy := (adj_iff_disjoint hk x y).mp hy.1
      exact hDis (Finset.disjoint_of_subset_left hy.2 hxy.symm)
    simp [hEmpty, hDis]

private theorem adjacency_incidence_sum {n k : ℕ} (hk : 0 < k)
    (T : Finset (Fin n)) (hTk : T.card ≤ k) :
    ((kneserGraph n k).adjMatrix ℝ).mulVecLin (incidence T) =
      ((n - k - T.card).choose (k - T.card) : ℝ) •
        ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card • incidence U := by
  funext x
  rw [Matrix.mulVecLin_apply, adjacency_incidence_apply hk T hTk,
    disjoint_indicator_eq_subset_sum T x.val]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, incidence]

private noncomputable def incidenceSpan (n k j : ℕ) :
    Submodule ℝ (KneserVertices n k → ℝ) :=
  Submodule.span ℝ (Set.range (fun T : {T : Finset (Fin n) // T.card ≤ j} => incidence T.val))

private theorem incidence_mem_span {n k j : ℕ} (T : Finset (Fin n)) (hT : T.card ≤ j) :
    incidence T ∈ incidenceSpan n k j :=
  Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩

private theorem incidence_eq_delta {n k : ℕ} (x y : KneserVertices n k) :
    incidence x.val y = if x = y then (1 : ℝ) else 0 := by
  have hs : x.val ⊆ y.val ↔ x = y := by
    constructor
    · intro h
      exact Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [x.property, y.property]))
    · rintro rfl
      exact Finset.Subset.refl _
  simp only [incidence, hs]

private theorem incidenceSpan_top (n k : ℕ) : incidenceSpan n k k = ⊤ := by
  apply top_unique
  intro v _
  have hVec : (∑ x : KneserVertices n k, v x • incidence x.val) = v := by
    funext y
    simp [Finset.sum_apply, incidence_eq_delta, Pi.smul_apply, smul_eq_mul]
  rw [← hVec]
  exact (incidenceSpan n k k).sum_mem fun x _ =>
    (incidenceSpan n k k).smul_mem (v x) (incidence_mem_span x.val x.property.le)

private noncomputable def kneserAdjacency (n k : ℕ) :
    (KneserVertices n k → ℝ) →ₗ[ℝ] (KneserVertices n k → ℝ) :=
  ((kneserGraph n k).adjMatrix ℝ).mulVecLin

private theorem incidenceSpan_base {n k : ℕ} (hk : 0 < k) :
    ∀ v ∈ incidenceSpan n k 0, kneserAdjacency n k v - kneserScalar n k 0 • v = 0 := by
  let A := kneserAdjacency n k - kneserScalar n k 0 • LinearMap.id
  have hsub : incidenceSpan n k 0 ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    have hEmpty : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    subst T
    change kneserAdjacency n k (incidence ∅) - kneserScalar n k 0 • incidence ∅ = 0
    funext x
    simp only [kneserAdjacency, Matrix.mulVecLin_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    rw [adjacency_incidence_apply hk ∅ (by simp)]
    simp [kneserScalar, incidence]
  intro v hv
  exact hsub hv

private theorem incidenceSpan_step {n k : ℕ} (hk : 0 < k)
    (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    ∀ v ∈ incidenceSpan n k j,
      kneserAdjacency n k v - kneserScalar n k j • v ∈ incidenceSpan n k (j - 1) := by
  let F := incidenceSpan n k (j - 1)
  let A := kneserAdjacency n k - kneserScalar n k j • LinearMap.id
  have hsub : incidenceSpan n k j ≤ F.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    change ((kneserGraph n k).adjMatrix ℝ).mulVecLin (incidence T) -
      kneserScalar n k j • incidence T ∈ F
    rw [adjacency_incidence_sum hk T (hT.trans hjk)]
    let c := ((n - k - T.card).choose (k - T.card) : ℝ)
    change c • (∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card • incidence U) -
      kneserScalar n k j • incidence T ∈ F
    by_cases heq : T.card = j
    · have hrem : ∑ U ∈ T.powerset.erase T, (-1 : ℝ) ^ U.card • incidence U ∈ F := by
        apply F.sum_mem
        intro U hU
        obtain ⟨hne, hpow⟩ := Finset.mem_erase.mp hU
        have hlt : U.card < T.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hpow, hne⟩)
        exact F.smul_mem _ (incidence_mem_span U (by omega))
      have hcoef : c * (-1 : ℝ) ^ T.card = kneserScalar n k j := by
        simp only [c, kneserScalar, heq]
        ring
      rw [← Finset.sum_erase_add T.powerset (fun U => (-1 : ℝ) ^ U.card • incidence (k := k) U)
          (Finset.mem_powerset.mpr (Finset.Subset.refl T)),
        smul_add, smul_smul, hcoef, add_sub_cancel_right]
      exact F.smul_mem c hrem
    · have hPrev : T.card ≤ j - 1 := by omega
      apply F.sub_mem _ (F.smul_mem _ (incidence_mem_span T hPrev))
      refine F.smul_mem c (F.sum_mem fun U hU => ?_)
      exact F.smul_mem _ (incidence_mem_span U
        ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hPrev))
  intro v hv
  exact hsub hv

private theorem kneserScalar_lower {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    {j : ℕ} (hj : j ≤ k) :
    -((n - k - 1).choose (k - 1) : ℝ) ≤ kneserScalar n k j := by
  by_cases hj0 : j = 0
  · rw [hj0, kneserScalar, pow_zero, one_mul]
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · have hLeft : (n - k - j).choose (k - j) = (n - k - j).choose (n - 2 * k) := by
      rw [← Nat.choose_symm (show k - j ≤ n - k - j by omega)]
      congr 1
      omega
    have hRight : (n - k - 1).choose (k - 1) = (n - k - 1).choose (n - 2 * k) := by
      rw [← Nat.choose_symm (show k - 1 ≤ n - k - 1 by omega)]
      congr 1
      omega
    have hCount : (n - k - j).choose (k - j) ≤ (n - k - 1).choose (k - 1) := by
      rw [hLeft, hRight]
      exact Nat.choose_mono _ (by omega)
    have hAbs : |kneserScalar n k j| = ((n - k - j).choose (k - j) : ℝ) := by
      simp [kneserScalar, abs_mul, abs_pow]
    calc
      _ ≤ -|kneserScalar n k j| := by rw [hAbs]; exact neg_le_neg (Nat.cast_le.mpr hCount)
      _ ≤ _ := neg_abs_le _

private theorem kneser_eigenvalues_lower {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    (i : KneserVertices n k) :
    -((n - k - 1).choose (k - 1) : ℝ) ≤
      (adjacency_isHermitian (kneserGraph n k)).eigenvalues i := by
  let hA := adjacency_isHermitian (kneserGraph n k)
  let v : KneserVertices n k → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro hv0
    have hz : hA.eigenvectorBasis i = 0 := by
      ext x
      exact congrFun hv0 x
    exact (hA.eigenvectorBasis.toBasis.ne_zero i) hz
  have hEig : kneserAdjacency n k v = hA.eigenvalues i • v :=
    hA.mulVec_eigenvectorBasis i
  obtain ⟨j, hj, he⟩ := eigenvalue_eq_filtration_scalar
    (kneserAdjacency n k) (incidenceSpan n k) (kneserScalar n k) k
    (incidenceSpan_top n k) (incidenceSpan_base hk) (fun j hj hjk => incidenceSpan_step hk j hj hjk)
    hv hEig
  change -((n - k - 1).choose (k - 1) : ℝ) ≤ hA.eigenvalues i
  rw [he]
  exact kneserScalar_lower hk hn hj

private theorem kneser_eigenvalue_attained {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    ∃ i, (adjacency_isHermitian (kneserGraph n k)).eigenvalues i =
      -((n - k - 1).choose (k - 1) : ℝ) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    norm_num [a, b] at he
  let R : Finset (Fin n) := ({a, b} : Finset (Fin n))ᶜ
  have hCard : R.card = n - 2 := by
    change (({a, b} : Finset (Fin n))ᶜ).card = n - 2
    rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
  obtain ⟨S, hSR, hS⟩ := Finset.exists_subset_card_eq (s := R) (n := k - 1) (by omega)
  have haS : a ∉ S := fun h => (Finset.mem_compl.mp (hSR h)) (by simp)
  have hbS : b ∉ S := fun h => (Finset.mem_compl.mp (hSR h)) (by simp)
  let x : KneserVertices n k := ⟨insert a S, by
    rw [Finset.card_insert_of_notMem haS, hS]
    omega⟩
  have hAx : a ∈ x.val := Finset.mem_insert_self a S
  have hBx : b ∉ x.val := by simp [x, hab.symm, hbS]
  let v : KneserVertices n k → ℝ := incidence {a} - incidence {b}
  have hv : v ≠ 0 := by
    intro h
    have hx := congrFun h x
    simp [v, incidence, hAx, hBx] at hx
  let c := ((n - k - 1).choose (k - 1) : ℝ)
  have hAdj (z : Fin n) (y : KneserVertices n k) :
      kneserAdjacency n k (incidence {z}) y = c * (1 - incidence {z} y) := by
    change ((kneserGraph n k).adjMatrix ℝ).mulVec (incidence {z}) y = _
    rw [adjacency_incidence_apply hk {z} (by rw [Finset.card_singleton]; omega)]
    by_cases hzy : z ∈ y.val <;> simp [c, incidence, Finset.disjoint_singleton_left, hzy]
  have he : kneserAdjacency n k v = (-c) • v := by
    funext y
    simp only [v, map_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAdj]
    ring
  have hSpec : -c ∈ spectrum ℝ ((kneserGraph n k).adjMatrix ℝ) := by
    rw [← Matrix.spectrum_toLin', Matrix.toLin'_apply']
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩).mem_spectrum
  rw [(adjacency_isHermitian (kneserGraph n k)).spectrum_real_eq_range_eigenvalues] at hSpec
  exact hSpec

/-- The least real eigenvalue of the actual adjacency matrix of the Kneser
graph is the binomial value in the proof of Lovász's Theorem 13. -/
theorem lovasz1979KneserLeastEigenvalue : Lovasz1979KneserLeastEigenvalue := by
  intro n k hk hn
  exact ⟨kneser_eigenvalues_lower hk hn, kneser_eigenvalue_attained hk hn⟩

run_cmd do
  let axioms ← Lean.collectAxioms ``lovasz1979KneserLeastEigenvalue
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The Kneser spectral theorem depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
