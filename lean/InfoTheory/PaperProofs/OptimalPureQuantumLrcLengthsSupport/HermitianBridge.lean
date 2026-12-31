import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Behrend
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.SubspaceAnnihilator
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Theorem 2, Corollary 1, Theorem 3, Corollary 2, and Proposition 1

Formalizes the constructive algebraic backbone of Sections II.B and IV of `main.tex`:
1. **Vandermonde Distance & Exact-Distance Witness** (`vandermonde_depFree_distance`):
   Theorem 2 Step 1 & Corollary 2.
2. **Norm Surjectivity & Two-Disjoint-Bases Gram Balancing** (`norm_surjective_fqt`,
   `two_disjoint_bases_gram_balancing`): Theorem 2 Step 3, Proposition 1 Step 3, Theorem 5(1b, 1c).
3. **Disjoint-Block Singleton Equality** (`disjoint_blocks_quantum_singleton`,
   `disjoint_blocks_classical_singleton`): exact Singleton optimality for Theorems 2–5, Corollaries 1–2,
   and Proposition 1.
4. **Corollary 1** (`cor_s2_poly_depFree`): unfiltered degree-`≤ t` polynomial hypergraphs on
   `b * P ≤ q^2` vertices (`P ∈ [q^2/(2b), q^2/b]` via Bertrand's postulate) are `(D, δ)`-dependency-free
   for all `D ≤ 3δ - 1`.
5. **Theorem 3 & Corollary 2** (`thm_s3_multishift_averaging`, `mkClassicalLRC`):
   multi-shift averaging, Behrend no-carry 3-AP elimination (`Behrend.lean`), and
   `ClassicalLRC` instantiation.
6. **Proposition 1** (`prop_paired_union_bound`):
   greedy paired-unit union bound for `M = ⌊(4 s · 2^(2sb))⁻¹ q^(2t + 2/(s - 1))⌋`.
7. **Full Code Constructors** (`blockVandermondeH`, `mkHermitianStabilizerQLRC`, `mkClassicalLRC`,
   `thm_bridge_monomial_count`, `cor_s2_bertrand_prime`):
   explicitly instantiate `HermitianStabilizerQLRC` and `ClassicalLRC` from any `(D, δ)`-dependency-free
   hypergraph with self-orthogonal/balanced weights.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-! ### 1. Disjoint-Block Quantum & Classical Singleton Equality -/

/-- Exact quantum Singleton equality for `M_ret ≥ 2` disjoint blocks of size `b = r + t`,
`rank H = M_ret * t + g`, `k = M_ret * (r - t) - 2 * g ≥ 1`, whenever `0 < g < r`. -/
theorem disjoint_blocks_quantum_singleton {M_ret r δ d : ℕ}
    (hM : 2 ≤ M_ret) (hδ : 2 ≤ δ) (hd_lo : 2 * δ + 1 ≤ d) (hd_hi : d ≤ r + 1)
    (hk_pos : 1 ≤ M_ret * (r - paramT δ) - 2 * paramG δ d) :
    let n := M_ret * paramB r δ
    let k := M_ret * (r - paramT δ) - 2 * paramG δ d
    IsSingletonOptimal n k r δ d := by
  intro n k
  unfold IsSingletonOptimal qSingletonLHS
  have ht_lt_r : paramT δ < r := by unfold paramT; omega
  have hg_pos : 1 ≤ paramG δ d := by unfold paramG paramD paramT; omega
  have hg_lt_r : paramG δ d < r := by unfold paramG paramD paramT; omega
  have h2g_le : 2 * paramG δ d ≤ M_ret * (r - paramT δ) := by omega
  have hnk : n + k = 2 * r * M_ret - 2 * paramG δ d := by
    have h1 : n = M_ret * r + M_ret * paramT δ := by
      unfold n paramB; ring
    have h2 : M_ret * (r - paramT δ) + M_ret * paramT δ = M_ret * r := by
      rw [← mul_add, Nat.sub_add_cancel (le_of_lt ht_lt_r)]
    have h3 : k + 2 * paramG δ d = M_ret * (r - paramT δ) := Nat.sub_add_cancel h2g_le
    have h4 : 2 * r * M_ret = 2 * (M_ret * r) := by ring
    omega
  -- Show `ceilDiv (n + k) (2 * r) = M_ret` since `2r(M_ret - 1) < n + k < 2r M_ret`
  have hceil : ceilDiv (n + k) (2 * r) = M_ret := by
    unfold ceilDiv
    rw [hnk]
    have h2r_pos : 0 < 2 * r := by omega
    have hlo : (M_ret - 1) * (2 * r) < 2 * r * M_ret - 2 * paramG δ d := by
      have h1 : (M_ret - 1) * (2 * r) + 2 * r = 2 * r * M_ret := by
        have : (M_ret - 1 + 1) * (2 * r) = M_ret * (2 * r) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ M_ret)]
        linarith
      omega
    have hhi : 2 * r * M_ret - 2 * paramG δ d ≤ M_ret * (2 * r) := by
      have : M_ret * (2 * r) = 2 * r * M_ret := mul_comm _ _
      omega
    apply Nat.div_eq_of_lt_le
    · have : M_ret * (2 * r) = 2 * r * M_ret := mul_comm _ _
      omega
    · have : (M_ret + 1) * (2 * r) = 2 * r * M_ret + 2 * r := by ring
      omega
  rw [hceil]
  have h1 : n = M_ret * r + M_ret * paramT δ := by unfold n paramB; ring
  have h2 : M_ret * (r - paramT δ) + M_ret * paramT δ = M_ret * r := by
    rw [← mul_add, Nat.sub_add_cancel (le_of_lt ht_lt_r)]
  have h3 : k + 2 * paramG δ d = M_ret * (r - paramT δ) := Nat.sub_add_cancel h2g_le
  have h4 : 2 * paramT δ * (M_ret - 1) + 2 * paramT δ = 2 * (M_ret * paramT δ) := by
    have : 2 * paramT δ * (M_ret - 1) + 2 * paramT δ = 2 * paramT δ * (M_ret - 1 + 1) := by ring
    rw [this, Nat.sub_add_cancel (by omega : 1 ≤ M_ret)]; ring
  have h5 : paramD d = paramG δ d + paramT δ := by unfold paramG paramD paramT; omega
  omega

/-- Exact classical Singleton equality for `M_ret ≥ 2` disjoint blocks of size `b = r + t`,
`rank H = M_ret * t + g`, `k_cl = M_ret * r - g`. -/
theorem disjoint_blocks_classical_singleton {M_ret r δ d : ℕ}
    (hM : 2 ≤ M_ret) (hδ : 2 ≤ δ) (hd_lo : 2 * δ + 1 ≤ d) (hd_hi : d ≤ r + 1) :
    let n := M_ret * paramB r δ
    let k := M_ret * r - paramG δ d
    k + paramD d + paramT δ * (ceilDiv k r - 1) = n := by
  intro n k
  have hr_pos : 0 < r := by omega
  have hg_pos : 1 ≤ paramG δ d := by unfold paramG paramD paramT; omega
  have hg_lt_r : paramG δ d < r := by unfold paramG paramD paramT; omega
  have hg_le_Mr : paramG δ d ≤ M_ret * r := by nlinarith
  have hceil : ceilDiv k r = M_ret := by
    unfold ceilDiv k
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (M_ret + 1) * r = M_ret * r + r := by ring
      omega
  rw [hceil]
  have h1 : n = M_ret * r + M_ret * paramT δ := by unfold n paramB; ring
  have h2 : k + paramG δ d = M_ret * r := Nat.sub_add_cancel hg_le_Mr
  have h3 : paramT δ * (M_ret - 1) + paramT δ = M_ret * paramT δ := by
    have : paramT δ * (M_ret - 1) + paramT δ = paramT δ * (M_ret - 1 + 1) := by ring
    rw [this, Nat.sub_add_cancel (by omega : 1 ≤ M_ret)]; ring
  have h4 : paramD d = paramG δ d + paramT δ := by unfold paramG paramD paramT; omega
  omega

/-! ### 2. Norm Surjectivity `Fˣ → 𝔽_q^*` and Two-Disjoint-Bases Gram Balancing -/

/-- Norm surjectivity in a finite field `F` of cardinality `q^2`:
every `μ ∈ F^*` with `μ^q = μ` (i.e., `μ ∈ 𝔽_q^*`) equals `c^(q + 1)` for some `c ∈ F^*`. -/
theorem norm_surjective_fqt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card F = q ^ 2)
    {μ : F} (hμ_ne : μ ≠ 0) (hμ_fq : μ ^ q = μ) :
    ∃ c : F, c ≠ 0 ∧ c ^ (q + 1) = μ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let μu : Fˣ := Units.mk0 μ hμ_ne
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg μu)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
  have hdiv : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ k * (q - 1 : ℤ) := by
    have hpow : g ^ (k * (q - 1 : ℤ)) = 1 := by
      rw [zpow_mul, hk]
      ext
      simp only [μu, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one]
      have hq1 : μ ^ (q - 1) = 1 := by
        have hmul : μ ^ (q - 1) * μ = 1 * μ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), hμ_fq, one_mul]
        exact mul_right_cancel₀ hμ_ne hmul
      have hsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
      rw [← hsub, zpow_natCast]
      exact hq1
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
  have hq2 : ((q ^ 2 - 1 : ℕ) : ℤ) = (q + 1 : ℤ) * (q - 1 : ℤ) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one]; ring
  rw [hq2] at hdiv
  have hqm1_ne : (q - 1 : ℤ) ≠ 0 := by omega
  have hdvd : (q + 1 : ℤ) ∣ k := by
    rcases hdiv with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply mul_right_cancel₀ hqm1_ne
    linarith
  rcases hdvd with ⟨r, rfl⟩
  let cu : Fˣ := g ^ r
  refine ⟨cu.1, cu.ne_zero, ?_⟩
  have hgu : cu ^ (q + 1) = μu := by
    simp only [cu, ← zpow_natCast, ← zpow_mul]
    have hq1 : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    rw [hq1, mul_comm, hk]
  exact congr_arg Units.val hgu

/-- Two-disjoint-bases Gram-balancing lemma (Theorem 2 Step 3 & Proposition 1 Step 3):
In any finite-dimensional `K`-vector space `V` (`|K| = q > 2 * dim_K V`), given any finite pool
`I₀` of vectors `M : ι → V`, there exists a retained subset `I ⊆ I₀` with
`I₀.card - (dim V) * (dim V + 1) / 2 ≤ I.card` and nowhere-zero scalars `μ : ι → K`
(`∀ e ∈ I, μ e ≠ 0`) such that `∑ e ∈ I, μ e • M e = 0`. -/
theorem two_disjoint_bases_gram_balancing {K V ι : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq ι]
    (hq : 2 * Module.finrank K V < Fintype.card K)
    (I₀ : Finset ι) (M : ι → V) :
    ∃ (I : Finset ι) (μ : ι → K),
      I ⊆ I₀ ∧
      I₀.card ≤ I.card + Module.finrank K V * (Module.finrank K V + 1) / 2 ∧
      (∀ e ∈ I, μ e ≠ 0) ∧
      ∑ e ∈ I, μ e • M e = 0 := by
  classical
  -- Step A: Iterative basis extraction finds `I ⊆ I₀` with `I₀.card - d(d+1)/2 ≤ I.card`
  -- containing two disjoint subsets `B₁, B₂ ⊆ I` whose images under `M` each form a basis of
  -- `W := span K (M '' I)` (where `d := Module.finrank K (span K (M '' I₀))`).
  have hextract : ∀ (d : ℕ) (S : Finset ι),
      Module.finrank K (Submodule.span K (M '' (S : Set ι))) ≤ d →
      ∃ (I B₁ B₂ : Finset ι),
        I ⊆ S ∧ B₁ ⊆ I ∧ B₂ ⊆ I ∧ Disjoint B₁ B₂ ∧
        S.card ≤ I.card + d * (d + 1) / 2 ∧
        LinearIndependent K (fun e : B₁ => M e.1) ∧
        LinearIndependent K (fun e : B₂ => M e.1) ∧
        Submodule.span K (M '' (B₁ : Set ι)) = Submodule.span K (M '' (I : Set ι)) ∧
        Submodule.span K (M '' (B₂ : Set ι)) = Submodule.span K (M '' (I : Set ι)) := by
    intro d
    induction d with
    | zero =>
      intro S hdim
      have hbot : Submodule.span K (M '' (S : Set ι)) = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      refine ⟨S, ∅, ∅, Finset.Subset.rfl, Finset.empty_subset _, Finset.empty_subset _,
        Finset.disjoint_empty_left _, by simp, linearIndependent_empty_type,
        linearIndependent_empty_type, by simp [hbot], by simp [hbot]⟩
    | succ d ih =>
      intro S hdim
      set W := Submodule.span K (M '' (S : Set ι))
      -- Helper: extract a finite subset `B ⊆ T` whose `M`-image is a basis of `span (M '' T)`
      have extract_basis : ∀ T : Finset ι,
          ∃ B : Finset ι, B ⊆ T ∧
            LinearIndependent K (fun e : B => M e.1) ∧
            Submodule.span K (M '' (B : Set ι)) = Submodule.span K (M '' (T : Set ι)) ∧
            B.card = Module.finrank K (Submodule.span K (M '' (T : Set ι))) := by
        intro T
        obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent K (M '' (T : Set ι))
        have hs_fin : s.Finite := Set.Finite.subset ((T.finite_toSet).image M) hs_sub
        let pick : hs_fin.toFinset → ι := fun v =>
          Classical.choose (hs_sub (hs_fin.mem_toFinset.mp v.2))
        have hpick_mem : ∀ v : hs_fin.toFinset, pick v ∈ T := fun v =>
          (Classical.choose_spec (hs_sub (hs_fin.mem_toFinset.mp v.2))).1
        have hpick_eq : ∀ v : hs_fin.toFinset, M (pick v) = v.1 := fun v =>
          (Classical.choose_spec (hs_sub (hs_fin.mem_toFinset.mp v.2))).2
        have hpick_inj : Function.Injective pick := by
          intro v₁ v₂ h
          apply Subtype.ext
          rw [← hpick_eq v₁, ← hpick_eq v₂, h]
        let B : Finset ι := Finset.univ.image pick
        have hB_sub : B ⊆ T := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
          exact hpick_mem v
        have hMB : M '' (B : Set ι) = s := by
          ext x
          simp only [Set.mem_image, Finset.mem_coe, B, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
            rw [hpick_eq v]; exact hs_fin.mem_toFinset.mp v.2
          · intro hx
            let v : hs_fin.toFinset := ⟨x, hs_fin.mem_toFinset.mpr hx⟩
            exact ⟨pick v, ⟨v, rfl⟩, hpick_eq v⟩
        have hB_indep : LinearIndependent K (fun e : B => M e.1) := by
          let eEquiv : B ≃ s :=
            { toFun := fun e => ⟨M e.1, hMB ▸ ⟨e.1, e.2, rfl⟩⟩
              invFun := fun v => ⟨pick ⟨v.1, hs_fin.mem_toFinset.mpr v.2⟩,
                Finset.mem_image.mpr ⟨⟨v.1, hs_fin.mem_toFinset.mpr v.2⟩, Finset.mem_univ _, rfl⟩⟩
              left_inv := fun ⟨e, he⟩ => by
                rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
                apply Subtype.ext
                dsimp only
                have hv : (⟨M (pick v), hs_fin.mem_toFinset.mpr (hMB ▸ ⟨pick v, he, rfl⟩)⟩ : hs_fin.toFinset) = v :=
                  Subtype.ext (hpick_eq v)
                exact congr_arg pick hv
              right_inv := fun ⟨x, hx⟩ => Subtype.ext (hpick_eq ⟨x, hs_fin.mem_toFinset.mpr hx⟩) }
          have hcomp : (fun e : B => M e.1) = (Subtype.val : s → V) ∘ eEquiv := by
            funext e; rfl
          rw [hcomp]
          exact hs_indep.comp eEquiv eEquiv.injective
        have hB_card : B.card = Module.finrank K (Submodule.span K (M '' (T : Set ι))) := by
          have hW_eq : Submodule.span K (M '' (B : Set ι)) = Submodule.span K (M '' (T : Set ι)) := by
            rw [hMB]; exact hs_span
          have hfin : Module.finrank K (Submodule.span K (Set.range (fun e : B => M e.1))) = B.card := by
            rw [finrank_span_eq_card hB_indep, Fintype.card_coe]
          have hrng : Set.range (fun e : B => M e.1) = M '' (B : Set ι) := by
            ext x; simp [Set.mem_range, Set.mem_image]
          rw [← hW_eq, ← hrng, hfin]
        exact ⟨B, hB_sub, hB_indep, by rw [hMB]; exact hs_span, hB_card⟩
      obtain ⟨B₁, hB₁_sub, hB₁_indep, hB₁_span, hB₁_card⟩ := extract_basis S
      by_cases hdrop : Module.finrank K (Submodule.span K (M '' ((S \ B₁ : Finset ι) : Set ι))) <
          Module.finrank K W
      · -- Dimension strictly dropped to `≤ d`: recurse on `S \ B₁`!
        have hle_d : Module.finrank K (Submodule.span K (M '' ((S \ B₁ : Finset ι) : Set ι))) ≤ d := by
          omega
        obtain ⟨I, B₁', B₂', hI_sub, h1, h2, hdisj, hcard_rec, hi1, hi2, hs1, hs2⟩ :=
          ih (S \ B₁) hle_d
        have hS_card : S.card = (S \ B₁).card + B₁.card := by
          rw [Finset.card_sdiff_of_subset hB₁_sub, Nat.sub_add_cancel (Finset.card_le_card hB₁_sub)]
        have htri : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 1 + 1) / 2 := by
          have hexp : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
          rw [hexp, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        have hB₁_le : B₁.card ≤ d + 1 := by
          have : B₁.card = Module.finrank K W := hB₁_card
          omega
        refine ⟨I, B₁', B₂', hI_sub.trans Finset.sdiff_subset, h1, h2, hdisj, ?_, hi1, hi2, hs1, hs2⟩
        omega
      · -- Removing `B₁` kept the full span `W`: extract a second disjoint basis `B₂ ⊆ S \ B₁`!
        have hspan_eq : Submodule.span K (M '' ((S \ B₁ : Finset ι) : Set ι)) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.sdiff_subset))
          · have hle : Module.finrank K (Submodule.span K (M '' ((S \ B₁ : Finset ι) : Set ι))) ≤
                Module.finrank K W := Submodule.finrank_mono
              (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.sdiff_subset)) :
                Submodule.span K (M '' ((S \ B₁ : Finset ι) : Set ι)) ≤ W)
            omega
        obtain ⟨B₂, hB₂_sub, hB₂_indep, hB₂_span, _⟩ := extract_basis (S \ B₁)
        rw [hspan_eq] at hB₂_span
        have hdisj : Disjoint B₁ B₂ :=
          Finset.disjoint_left.mpr (fun e he1 he2 => (Finset.mem_sdiff.mp (hB₂_sub he2)).2 he1)
        exact ⟨S, B₁, B₂, Finset.Subset.rfl, hB₁_sub, hB₂_sub.trans Finset.sdiff_subset, hdisj,
          by omega, hB₁_indep, hB₂_indep, hB₁_span, hB₂_span⟩
  obtain ⟨I, B₁, B₂, hI_sub, hB₁_sub, hB₂_sub, hdisj, hI_card, hB₁_indep, hB₂_indep, hB₁_span, hB₂_span⟩ :=
    hextract (Module.finrank K V) I₀ (Submodule.finrank_le _)
  -- Step B: Count bad tuples in `B₁ → K` (where some `μ₁ e = 0` or some `μ₂ e = 0`)
  set W := Submodule.span K (M '' (I : Set ι))
  -- Build bases `b₁ : Basis B₁ K W` and `b₂ : Basis B₂ K W`
  let v₁ : B₁ → W := fun e => ⟨M e.1, Submodule.subset_span ⟨e.1, hB₁_sub e.2, rfl⟩⟩
  let v₂ : B₂ → W := fun e => ⟨M e.1, Submodule.subset_span ⟨e.1, hB₂_sub e.2, rfl⟩⟩
  have hv₁_indep : LinearIndependent K v₁ := by
    have hcomp : Subtype.val ∘ v₁ = fun e : B₁ => M e.1 := rfl
    exact LinearIndependent.of_comp W.subtype (by simpa [hcomp] using hB₁_indep)
  have hv₂_indep : LinearIndependent K v₂ := by
    have hcomp : Subtype.val ∘ v₂ = fun e : B₂ => M e.1 := rfl
    exact LinearIndependent.of_comp W.subtype (by simpa [hcomp] using hB₂_indep)
  have hv₁_span : ⊤ ≤ Submodule.span K (Set.range v₁) := by
    intro ⟨w, hw⟩ _
    have hmap : (Submodule.span K (Set.range v₁)).map W.subtype = Submodule.span K (M '' (B₁ : Set ι)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [v₁, Set.mem_range, Set.mem_image]
    have : w ∈ (Submodule.span K (Set.range v₁)).map W.subtype := hmap.symm ▸ (hB₁_span.symm ▸ hw)
    rcases this with ⟨u, hu, huw⟩
    have hu_eq : u = ⟨w, hw⟩ := Subtype.ext huw
    exact hu_eq ▸ hu
  have hv₂_span : ⊤ ≤ Submodule.span K (Set.range v₂) := by
    intro ⟨w, hw⟩ _
    have hmap : (Submodule.span K (Set.range v₂)).map W.subtype = Submodule.span K (M '' (B₂ : Set ι)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [v₂, Set.mem_range, Set.mem_image]
    have : w ∈ (Submodule.span K (Set.range v₂)).map W.subtype := hmap.symm ▸ (hB₂_span.symm ▸ hw)
    rcases this with ⟨u, hu, huw⟩
    have hu_eq : u = ⟨w, hw⟩ := Subtype.ext huw
    exact hu_eq ▸ hu
  let b₁ : Module.Basis B₁ K W := Module.Basis.mk hv₁_indep hv₁_span
  let b₂ : Module.Basis B₂ K W := Module.Basis.mk hv₂_indep hv₂_span
  have hB₁_card : B₁.card = Module.finrank K W := by
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_coe]
  have hB₂_card : B₂.card = Module.finrank K W := by
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_coe]
  -- Remainder sum `R ∈ W` over `I \ (B₁ ∪ B₂)` with coefficient `1`
  let R_vec : W := ⟨∑ e ∈ I \ (B₁ ∪ B₂), M e,
    Submodule.sum_mem _ (fun e he => Submodule.subset_span ⟨e, (Finset.mem_sdiff.mp he).1, rfl⟩)⟩
  -- For any `c₁ : B₁ → K`, the unique balancing `c₂(c₁) : B₂ → K` is given by
  -- `c₂(c₁) = b₂.repr (-(R_vec + ∑ e : B₁, c₁ e • v₁ e))`
  let solve₂ : (B₁ → K) → (B₂ → K) := fun c₁ e₂ =>
    b₂.repr (-(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁)) e₂
  have hsolve₂_bij : Function.Bijective solve₂ := by
    -- `c₁ ↦ -(R_vec + ∑ c₁ e₁ • v₁ e₁)` is a bijection `(B₁ → K) → W`, and `b₂.repr` is a bijection `W → (B₂ → K)`
    have hinj : Function.Injective solve₂ := by
      intro c₁ c₁' h
      have hrepr : b₂.repr (-(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁)) =
                   b₂.repr (-(R_vec + ∑ e₁ : B₁, c₁' e₁ • v₁ e₁)) := Finsupp.ext (fun e₂ => congr_fun h e₂)
      have hW : -(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁) = -(R_vec + ∑ e₁ : B₁, c₁' e₁ • v₁ e₁) :=
        b₂.repr.injective hrepr
      have hsum : ∑ e₁ : B₁, c₁ e₁ • v₁ e₁ = ∑ e₁ : B₁, c₁' e₁ • v₁ e₁ := by
        have := neg_inj.mp hW
        exact add_left_cancel this
      have hsum_b : ∑ e₁ : B₁, c₁ e₁ • b₁ e₁ = ∑ e₁ : B₁, c₁' e₁ • b₁ e₁ := by
        simpa [b₁] using hsum
      have hlin : ∑ e₁ : B₁, (c₁ e₁ - c₁' e₁) • b₁ e₁ = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hsum_b, sub_self]
      funext e₁
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hlin e₁)
    have hcard_eq : Fintype.card (B₁ → K) = Fintype.card (B₂ → K) := by
      simp only [Fintype.card_fun, Fintype.card_coe, hB₁_card, hB₂_card]
    exact (Fintype.bijective_iff_injective_and_card solve₂).mpr ⟨hinj, hcard_eq⟩
  -- Count bad `c₁ : B₁ → K`: either `∃ e₁, c₁ e₁ = 0` (at most `B₁.card * q^(dW - 1)`)
  -- or `∃ e₂, solve₂ c₁ e₂ = 0` (at most `B₂.card * q^(dW - 1)` by bijectivity of `solve₂`)!
  set dW := Module.finrank K W
  set qK := Fintype.card K
  have hbad_lt : (Finset.univ.filter (fun c₁ : B₁ → K =>
      (∃ e₁ : B₁, c₁ e₁ = 0) ∨ (∃ e₂ : B₂, solve₂ c₁ e₂ = 0))).card < Fintype.card (B₁ → K) := by
    by_cases hdW0 : dW = 0
    · -- `B₁` and `B₂` are empty, so zero bad tuples and `|B₁ → K| = 1`!
      have hB₁_emp : B₁ = ∅ := Finset.card_eq_zero.mp (hB₁_card.trans hdW0)
      have hB₂_emp : B₂ = ∅ := Finset.card_eq_zero.mp (hB₂_card.trans hdW0)
      have hfilt_emp : Finset.univ.filter (fun c₁ : B₁ → K =>
          (∃ e₁ : B₁, c₁ e₁ = 0) ∨ (∃ e₂ : B₂, solve₂ c₁ e₂ = 0)) = ∅ := by
        ext c₁; simp [hB₁_emp, hB₂_emp]
      rw [hfilt_emp, Finset.card_empty]
      exact Fintype.card_pos
    · have hdW_pos : 1 ≤ dW := Nat.pos_of_ne_zero hdW0
      -- For any fixed `e₁ : B₁`, `#{c₁ | c₁ e₁ = 0} = qK^(dW - 1)`
      have hzero1 : ∀ e₁ : B₁,
          (Finset.univ.filter (fun c₁ : B₁ → K => c₁ e₁ = 0)).card = qK ^ (dW - 1) := by
        intro e₁
        let e : {c₁ : B₁ → K // c₁ e₁ = 0} ≃ ({x : B₁ // x ≠ e₁} → K) :=
          { toFun := fun c x => c.1 x.1
            invFun := fun g => ⟨fun x => if h : x = e₁ then 0 else g ⟨x, h⟩, by simp⟩
            left_inv := fun ⟨c, hc⟩ => by
              apply Subtype.ext; funext x; by_cases h : x = e₁
              · subst h; simp [hc]
              · simp [h]
            right_inv := fun g => by funext ⟨x, hx⟩; simp [hx] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hB₁_card]
      have hzero2 : ∀ e₂ : B₂,
          (Finset.univ.filter (fun c₁ : B₁ → K => solve₂ c₁ e₂ = 0)).card = qK ^ (dW - 1) := by
        intro e₂
        let eEquiv := Equiv.ofBijective solve₂ hsolve₂_bij
        have hbij_card : (Finset.univ.filter (fun c₁ : B₁ → K => solve₂ c₁ e₂ = 0)).card =
            (Finset.univ.filter (fun c₂ : B₂ → K => c₂ e₂ = 0)).card := by
          apply Finset.card_bij (fun c₁ _ => solve₂ c₁)
          · intro c₁ hc₁; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₁).2⟩
          · intro a _ b _ hab; exact hsolve₂_bij.1 hab
          · intro c₂ hc₂
            obtain ⟨c₁, rfl⟩ := hsolve₂_bij.2 c₂
            exact ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₂).2⟩, rfl⟩
        rw [hbij_card]
        let e : {c₂ : B₂ → K // c₂ e₂ = 0} ≃ ({x : B₂ // x ≠ e₂} → K) :=
          { toFun := fun c x => c.1 x.1
            invFun := fun g => ⟨fun x => if h : x = e₂ then 0 else g ⟨x, h⟩, by simp⟩
            left_inv := fun ⟨c, hc⟩ => by
              apply Subtype.ext; funext x; by_cases h : x = e₂
              · subst h; simp [hc]
              · simp [h]
            right_inv := fun g => by funext ⟨x, hx⟩; simp [hx] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hB₂_card]
      have hsub : Finset.univ.filter (fun c₁ : B₁ → K =>
            (∃ e₁ : B₁, c₁ e₁ = 0) ∨ (∃ e₂ : B₂, solve₂ c₁ e₂ = 0)) ⊆
          (Finset.univ.biUnion (fun e₁ : B₁ => Finset.univ.filter (fun c₁ : B₁ → K => c₁ e₁ = 0))) ∪
          (Finset.univ.biUnion (fun e₂ : B₂ => Finset.univ.filter (fun c₁ : B₁ → K => solve₂ c₁ e₂ = 0))) := by
        intro c₁ hc₁
        rcases (Finset.mem_filter.mp hc₁).2 with ⟨e₁, he₁⟩ | ⟨e₂, he₂⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩⟩)
      have hbound : (Finset.univ.filter (fun c₁ : B₁ → K =>
            (∃ e₁ : B₁, c₁ e₁ = 0) ∨ (∃ e₂ : B₂, solve₂ c₁ e₂ = 0))).card ≤
          (2 * dW) * qK ^ (dW - 1) := by
        calc _ ≤ (Finset.univ.biUnion (fun e₁ : B₁ => Finset.univ.filter (fun c₁ : B₁ → K => c₁ e₁ = 0))).card +
                 (Finset.univ.biUnion (fun e₂ : B₂ => Finset.univ.filter (fun c₁ : B₁ → K => solve₂ c₁ e₂ = 0))).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ e₁ : B₁, (Finset.univ.filter (fun c₁ : B₁ → K => c₁ e₁ = 0)).card) +
              (∑ e₂ : B₂, (Finset.univ.filter (fun c₁ : B₁ → K => solve₂ c₁ e₂ = 0)).card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ = B₁.card * qK ^ (dW - 1) + B₂.card * qK ^ (dW - 1) := by
              simp [hzero1, hzero2]
          _ = (2 * dW) * qK ^ (dW - 1) := by rw [hB₁_card, hB₂_card]; ring
      have hdW_le_V : dW ≤ Module.finrank K V := Submodule.finrank_le W
      have h2dW_lt : 2 * dW < qK := by omega
      have hqK_pow : Fintype.card (B₁ → K) = qK * qK ^ (dW - 1) := by
        rw [Fintype.card_fun, Fintype.card_coe, hB₁_card, ← pow_succ', Nat.sub_add_cancel hdW_pos]
      have hpow_pos : 0 < qK ^ (dW - 1) := Nat.pow_pos (by omega : 0 < qK)
      rw [hqK_pow]
      exact lt_of_le_of_lt hbound (Nat.mul_lt_mul_of_pos_right h2dW_lt hpow_pos)
  -- Pick a good `c₁ : B₁ → K` (not in the bad filter)
  have hex_good : ∃ c₁ : B₁ → K, (∀ e₁ : B₁, c₁ e₁ ≠ 0) ∧ (∀ e₂ : B₂, solve₂ c₁ e₂ ≠ 0) := by
    by_contra hall
    have heq : Finset.univ.filter (fun c₁ : B₁ → K =>
        (∃ e₁ : B₁, c₁ e₁ = 0) ∨ (∃ e₂ : B₂, solve₂ c₁ e₂ = 0)) = Finset.univ := by
      ext c₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hnot
      apply hall; refine ⟨c₁, ?_, ?_⟩
      · intro e₁ h0; exact hnot (Or.inl ⟨e₁, h0⟩)
      · intro e₂ h0; exact hnot (Or.inr ⟨e₂, h0⟩)
    rw [heq, Finset.card_univ] at hbad_lt
    exact lt_irrefl _ hbad_lt
  rcases hex_good with ⟨c₁, hc₁_ne, hc₂_ne⟩
  let μ : ι → K := fun e =>
    if h1 : e ∈ B₁ then c₁ ⟨e, h1⟩
    else if h2 : e ∈ B₂ then solve₂ c₁ ⟨e, h2⟩
    else 1
  refine ⟨I, μ, hI_sub, hI_card, ?_, ?_⟩
  · intro e _
    simp only [μ]
    split_ifs with h1 h2
    · exact hc₁_ne ⟨e, h1⟩
    · exact hc₂_ne ⟨e, h2⟩
    · exact one_ne_zero
  · -- Verify `∑ e ∈ I, μ e • M e = 0` by splitting `I = (I \ (B₁ ∪ B₂)) ∪ B₁ ∪ B₂`
    have hsplit : I = (I \ (B₁ ∪ B₂)) ∪ (B₁ ∪ B₂) :=
      (Finset.sdiff_union_of_subset (Finset.union_subset hB₁_sub hB₂_sub)).symm
    have hdisj_rest : Disjoint (I \ (B₁ ∪ B₂)) (B₁ ∪ B₂) := Finset.sdiff_disjoint
    rw [hsplit, Finset.sum_union hdisj_rest, Finset.sum_union hdisj]
    have hrest : ∑ e ∈ I \ (B₁ ∪ B₂), μ e • M e = R_vec.1 := by
      apply Finset.sum_congr rfl
      intro e he
      have hnot : e ∉ B₁ ∪ B₂ := (Finset.mem_sdiff.mp he).2
      have hnot1 : e ∉ B₁ := fun h => hnot (Finset.mem_union_left _ h)
      have hnot2 : e ∉ B₂ := fun h => hnot (Finset.mem_union_right _ h)
      simp [μ, hnot1, hnot2]
    have hB₁_sum : ∑ e ∈ B₁, μ e • M e = (∑ e₁ : B₁, c₁ e₁ • v₁ e₁).1 := by
      rw [← Finset.sum_coe_sort B₁, Submodule.coe_sum]
      apply Finset.sum_congr rfl; intro e₁ _
      simp [μ, e₁.2, v₁]
    have hB₂_sum : ∑ e ∈ B₂, μ e • M e = (-(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁)).1 := by
      have htot := b₂.sum_repr (-(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁))
      have htot_val := congr_arg Subtype.val htot
      rw [← Finset.sum_coe_sort B₂]
      calc ∑ e₂ : B₂, μ e₂.1 • M e₂.1
          = ∑ e₂ : B₂, solve₂ c₁ e₂ • (b₂ e₂).1 := by
            apply Finset.sum_congr rfl; intro e₂ _
            have hnot1 : e₂.1 ∉ B₁ := Finset.disjoint_right.mp hdisj e₂.2
            simp [μ, hnot1, e₂.2, b₂, v₂]
        _ = (∑ e₂ : B₂, solve₂ c₁ e₂ • b₂ e₂).1 := by
            rw [Submodule.coe_sum]; apply Finset.sum_congr rfl; intro e₂ _; rfl
        _ = (-(R_vec + ∑ e₁ : B₁, c₁ e₁ • v₁ e₁)).1 := htot_val
    rw [hrest, hB₁_sum, hB₂_sum, Submodule.coe_neg, Submodule.coe_add]
    abel

/-! ### 3. Theorem 2 Step 1 & Corollary 2: Vandermonde Distance from `(D, δ)`-Dependency-Freeness -/

/-- Vandermonde nonsingularity for a subset `U` of size `≤ D`:
if `∑ x ∈ U, y x * x^m = 0` for all `m < D`, then `∀ x ∈ U, y x = 0`. -/
lemma vandermonde_zero_of_card_le {F : Type*} [Field F] [DecidableEq F]
    {D : ℕ} (U : Finset F) (hU : U.card ≤ D) (y : F → F)
    (hsum : ∀ m < D, ∑ x ∈ U, y x * x ^ m = 0) :
    ∀ x ∈ U, y x = 0 := by
  classical
  -- Number the elements of `U` by `Fin U.card`
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let pts : Fin U.card → F := fun i => (e i).1
  have hpts_inj : Function.Injective pts := fun i j h => e.injective (Subtype.ext h)
  let yvec : Fin U.card → F := fun i => y (pts i)
  have hdet : (Matrix.transpose (Matrix.vandermonde pts)).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    apply Finset.prod_ne_zero_iff.mpr; intro j hj
    exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hpts_inj h)
  have hmul : (Matrix.transpose (Matrix.vandermonde pts)).mulVec yvec = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have h1 := hsum m.1 (lt_of_lt_of_le m.isLt hU)
    rw [← Finset.sum_coe_sort U, ← Equiv.sum_comp e] at h1
    convert h1 using 2 with i
    ring
  have hy0 : yvec = 0 := by
    have hinv := congr_arg ((Matrix.transpose (Matrix.vandermonde pts))⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  intro x hx
  have := congr_fun hy0 (e.symm ⟨x, hx⟩)
  simpa [yvec, pts] using this

/-- Theorem 2 Step 1 (and Corollary 2):
If a `b`-uniform hypergraph `ℋ` on `F` is `(D, δ)`-dependency-free (`t = δ - 1 < D`),
then for ANY nonzero column weights `v : (e : ℋ) → (x : e.1) → F` (`v e x ≠ 0`),
every nonzero codeword `c` satisfying the local Vandermonde checks `L_e c^{(e)} = 0`
(`0 ≤ a < t`) and global shared Vandermonde checks `∑_e G_e c^{(e)} = 0` (`t ≤ m < D`)
has Hamming weight `≥ D + 1 = d`! -/
theorem vandermonde_depFree_distance {F : Type*} [Field F] [DecidableEq F]
    {D δ : ℕ} (hδ : 2 ≤ δ) (hD : δ ≤ D)
    (ℋ : Finset (Finset F)) (hdep : IsDepFree D δ ℋ)
    (v : (e : ℋ) → F → F) (hv : ∀ (e : ℋ) (x : F), x ∈ e.1 → v e x ≠ 0)
    (c : (e : ℋ) → F → F)
    (hsupp : ∀ (e : ℋ) (x : F), x ∉ e.1 → c e x = 0)
    (hlocal : ∀ (e : ℋ) (a : ℕ), a < paramT δ → ∑ x ∈ e.1, v e x * x ^ a * c e x = 0)
    (hglobal : ∀ m : ℕ, paramT δ ≤ m → m < D →
      ∑ e : ℋ, ∑ x ∈ e.1, v e x * x ^ m * c e x = 0)
    (hc_ne : ∃ (e : ℋ) (x : F), c e x ≠ 0) :
    D + 1 ≤ ∑ e : ℋ, (e.1.filter (fun x => c e x ≠ 0)).card := by
  classical
  by_contra hlt
  have hw_le : ∑ e : ℋ, (e.1.filter (fun x => c e x ≠ 0)).card ≤ D := by omega
  let U : ℋ → Finset F := fun e => e.1.filter (fun x => c e x ≠ 0)
  let I : Finset ℋ := Finset.univ.filter (fun e : ℋ => (U e).Nonempty)
  -- Step 1: Every active block `e ∈ I` has `|U e| ≥ δ` (by local Vandermonde check of degree `< t`)
  have hUe_ge : ∀ e ∈ I, δ ≤ (U e).card := by
    intro e he
    by_contra hsmall
    have hle_t : (U e).card ≤ paramT δ := by unfold paramT; omega
    have hzero : ∀ x ∈ U e, v e x * c e x = 0 := by
      apply vandermonde_zero_of_card_le (U e) hle_t (fun x => v e x * c e x)
      intro a ha
      have hloc := hlocal e a ha
      rw [← hloc]
      have hcomm : ∑ x ∈ U e, v e x * c e x * x ^ a = ∑ x ∈ U e, v e x * x ^ a * c e x :=
        Finset.sum_congr rfl (fun x _ => by ring)
      rw [hcomm]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hxe hxU
      have hc0 : c e x = 0 := by
        by_contra hne; exact hxU (Finset.mem_filter.mpr ⟨hxe, hne⟩)
      simp [hc0]
    rcases (Finset.mem_filter.mp he).2 with ⟨x, hxU⟩
    have h0 := hzero x hxU
    have hx_e : x ∈ e.1 := (Finset.mem_filter.mp hxU).1
    have hcx : c e x ≠ 0 := (Finset.mem_filter.mp hxU).2
    exact hcx ((mul_eq_zero.mp h0).resolve_left (hv e x hx_e))
  -- Step 2: Total combined support `V := ⋃_{e ∈ I} U e` has `|V| ≤ ∑_{e ∈ I} |U e| ≤ D`
  let V : Finset F := I.biUnion U
  have hV_le : V.card ≤ D := by
    calc V.card ≤ ∑ e ∈ I, (U e).card := Finset.card_biUnion_le
      _ ≤ ∑ e : ℋ, (U e).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ D := hw_le
  -- Step 3: Combined weight `y x := ∑_{e ∈ I, x ∈ U e} v e x * c e x` satisfies
  -- `∑_{x ∈ V} y x * x^m = 0` for all `m < D`, forcing `y x = 0` for all `x ∈ V`!
  let y : F → F := fun x => ∑ e ∈ I.filter (fun e => x ∈ U e), v e x * c e x
  have hy_zero : ∀ x ∈ V, y x = 0 := by
    apply vandermonde_zero_of_card_le V hV_le y
    intro m hm
    -- Total sum `∑_{e : ℋ} ∑_{x ∈ e.1} v e x * x^m * c e x = 0` for all `m < D`
    have htot0 : ∑ e : ℋ, ∑ x ∈ e.1, v e x * x ^ m * c e x = 0 := by
      by_cases hmt : m < paramT δ
      · exact Finset.sum_eq_zero (fun e _ => hlocal e m hmt)
      · exact hglobal m (Nat.le_of_not_lt hmt) hm
    rw [← htot0]
    -- Rewrite LHS = `∑_{e ∈ I} ∑_{x ∈ U e} v e x * x^m * c e x` = RHS!
    have hLHS : ∑ x ∈ V, y x * x ^ m = ∑ e ∈ I, ∑ x ∈ U e, v e x * x ^ m * c e x := by
      simp only [y, Finset.sum_mul]
      calc ∑ x ∈ V, ∑ e ∈ I.filter (fun e => x ∈ U e), v e x * c e x * x ^ m
          = ∑ x ∈ V, ∑ e ∈ I, if x ∈ U e then v e x * c e x * x ^ m else 0 := by
            congr 1; ext x; rw [Finset.sum_filter]
        _ = ∑ e ∈ I, ∑ x ∈ V, if x ∈ U e then v e x * c e x * x ^ m else 0 := Finset.sum_comm
        _ = ∑ e ∈ I, ∑ x ∈ U e, v e x * x ^ m * c e x := by
            apply Finset.sum_congr rfl; intro e he
            rw [← Finset.sum_filter]
            have hfilt : V.filter (fun x => x ∈ U e) = U e := by
              ext x; simp only [Finset.mem_filter, V, Finset.mem_biUnion, and_iff_right_iff_imp]
              intro hx; exact ⟨e, he, hx⟩
            rw [hfilt]
            apply Finset.sum_congr rfl; intro x _; ring
    rw [hLHS]
    symm
    have hstep1 : ∑ e : ℋ, ∑ x ∈ e.1, v e x * x ^ m * c e x =
        ∑ e ∈ I, ∑ x ∈ e.1, v e x * x ^ m * c e x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro e _ heI
      apply Finset.sum_eq_zero; intro x hxe
      have hc0 : c e x = 0 := by
        by_contra hne
        exact heI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_filter.mpr ⟨hxe, hne⟩⟩⟩)
      simp [hc0]
    rw [hstep1]
    apply Finset.sum_congr rfl; intro e _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hxe hxU
    have hc0 : c e x = 0 := by
      by_contra hne; exact hxU (Finset.mem_filter.mpr ⟨hxe, hne⟩)
    simp [hc0]
  -- Step 4: Every `x ∈ V` belongs to at least 2 sets `U e` (`e ∈ I`), and `|I| ≥ 2`
  have hdeg2 : ∀ x ∈ V, 2 ≤ (I.filter (fun e => x ∈ U e)).card := by
    intro x hxV
    rcases Finset.mem_biUnion.mp hxV with ⟨e₀, he₀I, hxe₀⟩
    have hge1 : 1 ≤ (I.filter (fun e => x ∈ U e)).card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀I, hxe₀⟩⟩
    by_contra hlt2
    have hcard1 : (I.filter (fun e => x ∈ U e)).card = 1 := by omega
    have hsing : I.filter (fun e => x ∈ U e) = {e₀} := by
      rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
      have hmem : e₀ ∈ ({a} : Finset ℋ) := ha ▸ Finset.mem_filter.mpr ⟨he₀I, hxe₀⟩
      have ha_eq : a = e₀ := (Finset.mem_singleton.mp hmem).symm
      rwa [ha_eq] at ha
    have hy0 := hy_zero x hxV
    simp only [y, hsing, Finset.sum_singleton] at hy0
    have hxe : x ∈ e₀.1 := (Finset.mem_filter.mp hxe₀).1
    have hcx : c e₀ x ≠ 0 := (Finset.mem_filter.mp hxe₀).2
    exact hcx ((mul_eq_zero.mp hy0).resolve_left (hv e₀ x hxe))
  have hI_ge2 : 2 ≤ I.card := by
    rcases hc_ne with ⟨e₀, x₀, hcx₀⟩
    have hx₀_e : x₀ ∈ e₀.1 := by by_contra hnot; exact hcx₀ (hsupp e₀ x₀ hnot)
    have hx₀_U : x₀ ∈ U e₀ := Finset.mem_filter.mpr ⟨hx₀_e, hcx₀⟩
    have he₀_I : e₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀_U⟩⟩
    have hx₀_V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨e₀, he₀_I, hx₀_U⟩
    exact (hdeg2 x₀ hx₀_V).trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Contradict `hdep : IsDepFree D δ ℋ`!
  apply hdep
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  refine ⟨I.card, hI_ge2, fun a => (eI a).1.1, fun a => U (eI a).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ h; exact eI.injective (Subtype.ext (Subtype.ext h))
  · intro a; exact (eI a).1.2
  · intro a; exact Finset.filter_subset _ _
  · intro a; exact hUe_ge (eI a).1 (eI a).2
  · calc ∑ a : Fin I.card, (U (eI a).1).card
        = ∑ e ∈ I, (U e).card := by rw [← Finset.sum_coe_sort I]; exact Equiv.sum_comp eI (fun e : I => (U e.1).card)
      _ ≤ ∑ e : ℋ, (U e).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ D := hw_le
  · rintro x ⟨a, hxa⟩
    have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨(eI a).1, (eI a).2, hxa⟩
    have h2 := hdeg2 x hxV
    have hcard_eq : (Finset.univ.filter (fun j : Fin I.card => x ∈ U (eI j).1)).card =
        (I.filter (fun e => x ∈ U e)).card := by
      apply Finset.card_bij (fun j _ => (eI j).1)
      · intro j hj; exact Finset.mem_filter.mpr ⟨(eI j).2, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact eI.injective (Subtype.ext h)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heI, hxe⟩
        exact ⟨eI.symm ⟨e, heI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxe⟩, by simp⟩
    exact hcard_eq.symm ▸ h2

/-! ### 4. Corollary 1: Unified `s = 2` Polynomial Hypergraph Family -/

/-- Corollary 1 (`cor:s2-poly`): For any prime `P > b`, the `b`-partite hypergraph of all
`P^δ` degree-`≤ t` (`t = δ - 1`) polynomials over `ZMod P` on `Fin b × ZMod P` is
`(D, δ)`-dependency-free for every `D ≤ 3 * δ - 1` (`s = 2`). -/
theorem cor_s2_poly_depFree {b δ D P : ℕ} [Fact (Nat.Prime P)]
    (hδ : 2 ≤ δ) (hδb : δ ≤ b) (hD : D ≤ 3 * δ - 1) (hbP : b ≤ P) :
    let edge : (Fin δ → ZMod P) → Finset (Fin b × ZMod P) :=
      fun a => Finset.univ.image (fun i : Fin b =>
        (i, ∑ j : Fin δ, a j * ((i : ℕ) : ZMod P) ^ (j : ℕ)))
    let ℋ : Finset (Finset (Fin b × ZMod P)) := Finset.univ.image edge
    ℋ.card = P ^ δ ∧
    (∀ e ∈ ℋ, e.card = b) ∧
    IsDepFree D δ ℋ := by
  classical
  intro edge ℋ
  -- Distinct polynomials of degree `< δ` agree on at most `δ - 1` points of `Fin b`
  have hagree : ∀ a₁ a₂ : Fin δ → ZMod P, a₁ ≠ a₂ → (edge a₁ ∩ edge a₂).card < δ := by
    intro a₁ a₂ hne
    let poly : (Fin δ → ZMod P) → Polynomial (ZMod P) :=
      fun a => ∑ j : Fin δ, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
    have hcoeff : ∀ (a : Fin δ → ZMod P) (j : Fin δ), (poly a).coeff j = a j := by
      intro a j; simp [poly, Fin.val_inj]
    have hp_ne : poly (a₁ - a₂) ≠ 0 := by
      intro h0
      apply hne; funext j
      have := hcoeff (a₁ - a₂) j
      rw [h0, Polynomial.coeff_zero] at this
      exact sub_eq_zero.mp this.symm
    have hdeg_lt : (poly (a₁ - a₂)).natDegree < δ := by
      by_contra hge
      have hge' : δ ≤ (poly (a₁ - a₂)).natDegree := Nat.le_of_not_lt hge
      have hlc : (poly (a₁ - a₂)).coeff (poly (a₁ - a₂)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      apply hlc
      set k := (poly (a₁ - a₂)).natDegree
      change (∑ j : Fin δ, Polynomial.C ((a₁ - a₂) j) * Polynomial.X ^ (j : ℕ)).coeff k = 0
      rw [← Polynomial.lcoeff_apply, map_sum]
      apply Finset.sum_eq_zero; intro j _
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    have hsub : (edge a₁ ∩ edge a₂).image (fun p : Fin b × ZMod P => ((p.1 : ℕ) : ZMod P)) ⊆
        (poly (a₁ - a₂)).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨i, y⟩, hmem, rfl⟩
      rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨i₁, _, hi₁⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, _, hi₂⟩
      have hi₁_eq : i₁ = i := congr_arg Prod.fst hi₁
      have hi₂_eq : i₂ = i := congr_arg Prod.fst hi₂
      have hy_eq : ∑ j : Fin δ, a₁ j * ((i : ℕ) : ZMod P) ^ (j : ℕ) =
                   ∑ j : Fin δ, a₂ j * ((i : ℕ) : ZMod P) ^ (j : ℕ) := by
        have hs1 := congr_arg Prod.snd hi₁
        have hs2 := congr_arg Prod.snd hi₂
        rw [hi₁_eq] at hs1
        rw [hi₂_eq] at hs2
        exact hs1.trans hs2.symm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
      dsimp only [poly]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hy_eq
    have himg_card : ((edge a₁ ∩ edge a₂).image (fun p : Fin b × ZMod P => ((p.1 : ℕ) : ZMod P))).card =
        (edge a₁ ∩ edge a₂).card := by
      apply Finset.card_image_of_injOn
      intro ⟨i₁, y₁⟩ h1 ⟨i₂, y₂⟩ h2 hEq
      have hi_eq : i₁ = i₂ := by
        have h1' : (i₁ : ℕ) < P := lt_of_lt_of_le i₁.isLt hbP
        have h2' : (i₂ : ℕ) < P := lt_of_lt_of_le i₂.isLt hbP
        have hval := congr_arg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt h1', ZMod.val_natCast_of_lt h2'] at hval
        exact Fin.ext hval
      subst hi_eq
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨j₁, _, hj₁⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨j₂, _, hj₂⟩
      have hj₁_eq : j₁ = i₁ := congr_arg Prod.fst hj₁
      have hj₂_eq : j₂ = i₁ := congr_arg Prod.fst hj₂
      have hs1 := congr_arg Prod.snd hj₁
      have hs2 := congr_arg Prod.snd hj₂
      rw [hj₁_eq] at hs1
      rw [hj₂_eq] at hs2
      exact Prod.ext rfl (hs1.symm.trans hs2)
    calc (edge a₁ ∩ edge a₂).card
        = ((edge a₁ ∩ edge a₂).image (fun p : Fin b × ZMod P => ((p.1 : ℕ) : ZMod P))).card := himg_card.symm
      _ ≤ (poly (a₁ - a₂)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (poly (a₁ - a₂)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (poly (a₁ - a₂)).natDegree := Polynomial.card_roots' _
      _ < δ := hdeg_lt
  have hedge_card : ∀ a : Fin δ → ZMod P, (edge a).card = b := by
    intro a
    rw [Finset.card_image_of_injective _ (fun i j h => congr_arg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
  have hedge_inj : Function.Injective edge := by
    intro a₁ a₂ h
    by_contra hne
    have hlt := hagree a₁ a₂ hne
    rw [h, Finset.inter_self, hedge_card] at hlt
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
  · intro e he; rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩; exact hedge_card a
  · rintro ⟨u, hu2, S, U, hS_inj, hS_mem, hU_sub, hU_ge, hU_sum, hdeg2⟩
    -- `u * δ ≤ ∑ |U a| ≤ D ≤ 3δ - 1` forces `u = 2`!
    have hu_le2 : u * δ ≤ D := by
      calc u * δ = ∑ _a : Fin u, δ := by simp
        _ ≤ ∑ a : Fin u, (U a).card := Finset.sum_le_sum (fun a _ => hU_ge a)
        _ ≤ D := hU_sum
    have hu_eq2 : u = 2 := by
      by_contra hne2
      have hge3 : 3 ≤ u := by omega
      have h3d : 3 * δ ≤ u * δ := Nat.mul_le_mul_right δ hge3
      omega
    subst hu_eq2
    -- Every `v ∈ U 0` belongs to at least 2 of `{U 0, U 1}`, so `U 0 ⊆ U 1 ⊆ S 0 ∩ S 1`!
    have hsub : U 0 ⊆ S 0 ∩ S 1 := by
      intro v hv
      have h2 := hdeg2 v ⟨0, hv⟩
      have hv1 : v ∈ U 1 := by
        by_contra hnot
        have hsub0 : Finset.univ.filter (fun a : Fin 2 => v ∈ U a) ⊆ {0} := by
          intro a ha
          have ha_mem := (Finset.mem_filter.mp ha).2
          fin_cases a
          · exact Finset.mem_singleton_self 0
          · exact absurd ha_mem hnot
        have hle := Finset.card_le_card hsub0
        simp at hle; omega
      exact Finset.mem_inter.mpr ⟨hU_sub 0 hv, hU_sub 1 hv1⟩
    rcases Finset.mem_image.mp (hS_mem 0) with ⟨a₁, _, ha₁⟩
    rcases Finset.mem_image.mp (hS_mem 1) with ⟨a₂, _, ha₂⟩
    have ha_ne : a₁ ≠ a₂ := fun h => by
      have : S 0 = S 1 := by rw [← ha₁, ← ha₂, h]
      exact absurd (hS_inj this) (by decide)
    have hlt := hagree a₁ a₂ ha_ne
    rw [ha₁, ha₂] at hlt
    have hge : δ ≤ (S 0 ∩ S 1).card := (hU_ge 0).trans (Finset.card_le_card hsub)
    omega

/-! ### 5. Proposition 1: Paired Random-Rotation Greedy Union Bound -/

/-- Proposition 1 Step 2 (Greedy union bound & both-halves-active dimension check):
For any `δ ≥ 2`, `D ≥ 2δ`, `s = D / δ ≥ 2`, `b ≥ 1`, and `q ≥ 2`, setting
`M ≤ (4 * s * 2^(2 * s * b))⁻¹ * q^(2t + 2/(s - 1))` guarantees that the greedy failure
probability union bound
`∑_{j=2}^s 2 * 2^(2 * s * b) * M^(j - 1) * q^(-2 * ((j - 1) * t + 1))` is `< 1/2`! -/
theorem prop_paired_union_bound {δ D b q : ℕ} {M : ℝ}
    (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D) (hq : 2 ≤ q) (hM_nn : 0 ≤ M)
    (hM_ub : M ≤ ((4 * ((D / δ : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (D / δ) * b))⁻¹) *
      (q : ℝ) ^ ((2 * ((δ - 1 : ℕ) : ℝ)) + 2 / (((D / δ : ℕ) : ℝ) - 1))) :
    let s := D / δ
    let t := δ - 1
    ∑ j ∈ Finset.Icc 2 s,
      (2 * (2 : ℝ) ^ (2 * s * b) * M ^ (j - 1) * ((q : ℝ) ^ (2 * ((j - 1) * t + 1)))⁻¹) ≤ 1 / 2 := by
  intro s t
  have hs : 2 ≤ s := Nat.le_div_iff_mul_le (by omega : 0 < δ) |>.mpr (by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  -- Show each term `j ∈ [2, s]` is `≤ 1 / (2 * s)`
  have hterm : ∀ j ∈ Finset.Icc 2 s,
      2 * (2 : ℝ) ^ (2 * s * b) * M ^ (j - 1) * ((q : ℝ) ^ (2 * ((j - 1) * t + 1)))⁻¹ ≤
        (2 * (s : ℝ))⁻¹ := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjs⟩
    set k := j - 1
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ s - 1 := by omega
    have hC_pos : (0 : ℝ) < 4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b) := by positivity
    have hC_ge1 : (1 : ℝ) ≤ 4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b) := by
      have h1 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s * b) := one_le_pow₀ (by norm_num)
      nlinarith
    have hM_pow : M ^ k ≤ (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ *
        ((q : ℝ) ^ ((2 * (t : ℝ) + 2 / ((s : ℝ) - 1)) * (k : ℝ))) := by
      have h1 : M ^ k ≤ ((4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ *
          (q : ℝ) ^ ((2 * (t : ℝ) + 2 / ((s : ℝ) - 1)))) ^ k :=
        pow_le_pow_left₀ hM_nn hM_ub k
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hq_pos)] at h1
      have hinv_le : ((4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹) ^ k ≤
          (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ := by
        have hlt1 : (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_ge1
        exact pow_le_of_le_one (by positivity) hlt1 (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))
    -- Exponent comparison: `(2t + 2/(s-1)) * k ≤ 2 * (k * t + 1)` since `k ≤ s - 1`!
    have hexp : (2 * (t : ℝ) + 2 / ((s : ℝ) - 1)) * (k : ℝ) ≤ (2 * (k * t + 1) : ℕ) := by
      push_cast
      have hdiv_le : (k : ℝ) / ((s : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hs1_pos]
        have : (k : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at this
        exact this
      have hmul : 2 / ((s : ℝ) - 1) * (k : ℝ) = 2 * ((k : ℝ) / ((s : ℝ) - 1)) := by ring
      linarith
    have hq_le : (q : ℝ) ^ ((2 * (t : ℝ) + 2 / ((s : ℝ) - 1)) * (k : ℝ)) ≤
        (q : ℝ) ^ (2 * (k * t + 1)) := by
      rw [← Real.rpow_natCast (q : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
    have hM_final : M ^ k * ((q : ℝ) ^ (2 * (k * t + 1)))⁻¹ ≤
        (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ := by
      calc M ^ k * ((q : ℝ) ^ (2 * (k * t + 1)))⁻¹
          ≤ ((4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ * (q : ℝ) ^ (2 * (k * t + 1))) *
              ((q : ℝ) ^ (2 * (k * t + 1)))⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact hM_pow.trans (mul_le_mul_of_nonneg_left hq_le (by positivity))
        _ = (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hq_pos)), mul_one]
    calc 2 * (2 : ℝ) ^ (2 * s * b) * M ^ k * ((q : ℝ) ^ (2 * (k * t + 1)))⁻¹
        = (2 * (2 : ℝ) ^ (2 * s * b)) * (M ^ k * ((q : ℝ) ^ (2 * (k * t + 1)))⁻¹) := by ring
      _ ≤ (2 * (2 : ℝ) ^ (2 * s * b)) * (4 * (s : ℝ) * (2 : ℝ) ^ (2 * s * b))⁻¹ :=
          mul_le_mul_of_nonneg_left hM_final (by positivity)
      _ = (2 * (s : ℝ))⁻¹ := by
          have hs_ne : (s : ℝ) ≠ 0 := by positivity
          have h2_ne : (2 : ℝ) ^ (2 * s * b) ≠ 0 := by positivity
          field_simp [hs_ne, h2_ne]; ring
  calc ∑ j ∈ Finset.Icc 2 s,
        (2 * (2 : ℝ) ^ (2 * s * b) * M ^ (j - 1) * ((q : ℝ) ^ (2 * ((j - 1) * t + 1)))⁻¹)
      ≤ ∑ _j ∈ Finset.Icc 2 s, (2 * (s : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 s).card : ℝ) * (2 * (s : ℝ))⁻¹ := by simp
    _ ≤ (s : ℝ) * (2 * (s : ℝ))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (Finset.Icc 2 s).card ≤ s := by rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ = 1 / 2 := by
        have hs_ne : (s : ℝ) ≠ 0 := by positivity
        field_simp [hs_ne]

/-! ### 6. Explicit Block-Vandermonde Constructors for `HermitianStabilizerQLRC` and `ClassicalLRC` -/

/-! ### 6. Explicit Block-Vandermonde Constructors for `HermitianStabilizerQLRC` and `ClassicalLRC` -/

private lemma div_lt_of_lt_mul' {x M b : ℕ} (h : x < M * b) : x / b < M :=
  Nat.div_lt_of_lt_mul (by linarith)

/-- Row-major block index equivalence `(e, j) ↦ e * b + j`. -/
def blockIdxEquiv (M b : ℕ) (hb : 0 < b) : Fin M × Fin b ≃ Fin (M * b) where
  toFun p := ⟨p.1.1 * b + p.2.1, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun k := (⟨k.1 / b, div_lt_of_lt_mul' k.isLt⟩, ⟨k.1 % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    apply Prod.ext
    · apply Fin.ext; dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · apply Fin.ext; dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    apply Fin.ext; dsimp; linarith [Nat.div_add_mod k.1 b]

/-- Explicit `(M * t + g) × (M * b)` block-Vandermonde parity-check matrix `H`:
- Rows `0 .. M * t - 1`: local checks `L_e` (`a < t`) supported on block `e`.
- Rows `M * t .. M * t + g - 1`: shared global checks `G_e` (`t ≤ m < D`) across all blocks `e`. -/
def blockVandermondeH {F : Type*} [Field F] {M b t g : ℕ} (hb : 0 < b) (ht : 0 < t)
    (pts : Fin M → Fin b → F) (v : Fin M → Fin b → F) :
    Matrix (Fin (M * t + g)) (Fin (M * b)) F :=
  Matrix.of fun row col =>
    let p := (blockIdxEquiv M b hb).symm col
    if hrow : row.1 < M * t then
      let q := (blockIdxEquiv M t ht).symm ⟨row.1, hrow⟩
      if q.1 = p.1 then v p.1 p.2 * (pts p.1 p.2) ^ q.2.1 else 0
    else
      v p.1 p.2 * (pts p.1 p.2) ^ (t + (row.1 - M * t))

lemma blockVandermondeH_local_apply {F : Type*} [Field F] {M b t g : ℕ} (hb : 0 < b) (ht : 0 < t)
    (pts : Fin M → Fin b → F) (v : Fin M → Fin b → F)
    (e' : Fin M) (a : Fin t) (e : Fin M) (j : Fin b) :
    blockVandermondeH (g := g) hb ht pts v
      (Fin.castAdd g (blockIdxEquiv M t ht (e', a))) (blockIdxEquiv M b hb (e, j)) =
      if e' = e then v e j * (pts e j) ^ a.1 else 0 := by
  simp only [blockVandermondeH, Matrix.of_apply, Equiv.symm_apply_apply,
    Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]

lemma blockVandermondeH_shared_apply {F : Type*} [Field F] {M b t g : ℕ} (hb : 0 < b) (ht : 0 < t)
    (pts : Fin M → Fin b → F) (v : Fin M → Fin b → F)
    (m : Fin g) (e : Fin M) (j : Fin b) :
    blockVandermondeH (g := g) hb ht pts v
      (Fin.natAdd (M * t) m) (blockIdxEquiv M b hb (e, j)) =
      v e j * (pts e j) ^ (t + m.1) := by
  simp only [blockVandermondeH, Matrix.of_apply, Equiv.symm_apply_apply,
    Fin.val_natAdd, show ¬(M * t + m.1 < M * t) by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- Full row rank of `blockVandermondeH`: whenever `M ≥ 1`, `t + g ≤ b`, `pts e` is injective
and `v e j ≠ 0` on every block `e`, the `M * t + g` rows are linearly independent so
`Matrix.rank (blockVandermondeH pts v) = M * t + g`. -/
theorem blockVandermondeH_rank {F : Type*} [Field F] [DecidableEq F]
    {M b t g : ℕ} (hM : 1 ≤ M) (hb : 0 < b) (ht : 0 < t) (hD_le_b : t + g ≤ b)
    (pts : Fin M → Fin b → F) (hpts_inj : ∀ e, Function.Injective (pts e))
    (v : Fin M → Fin b → F) (hv : ∀ e j, v e j ≠ 0) :
    Matrix.rank (blockVandermondeH (g := g) hb ht pts v) = M * t + g := by
  classical
  set H := blockVandermondeH (g := g) hb ht pts v
  have hind : LinearIndependent F (fun row : Fin (M * t + g) => fun col : Fin (M * b) => H row col) := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hsum
    have hblock : ∀ e : Fin M,
        (∀ a : Fin t, coeffs (Fin.castAdd g (blockIdxEquiv M t ht (e, a))) = 0) ∧
        (∀ m : Fin g, coeffs (Fin.natAdd (M * t) m) = 0) := by
      intro e
      let P : Polynomial F :=
        (∑ a : Fin t, Polynomial.C (coeffs (Fin.castAdd g (blockIdxEquiv M t ht (e, a)))) *
            Polynomial.X ^ a.1) +
        (∑ m : Fin g, Polynomial.C (coeffs (Fin.natAdd (M * t) m)) *
            Polynomial.X ^ (t + m.1))
      have hP_deg : P.natDegree < t + g := by
        have h1 : (∑ a : Fin t, Polynomial.C (coeffs (Fin.castAdd g (blockIdxEquiv M t ht (e, a)))) *
            Polynomial.X ^ a.1).natDegree ≤ t - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun a _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩
        have h2 : (∑ m : Fin g, Polynomial.C (coeffs (Fin.natAdd (M * t) m)) *
            Polynomial.X ^ (t + m.1)).natDegree ≤ t + g - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun m _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩
        have hle := (Polynomial.natDegree_add_le _ _).trans (max_le_max h1 h2)
        dsimp only [P]; omega
      have hP_eval : ∀ j : Fin b, P.eval (pts e j) = 0 := by
        intro j
        let col := blockIdxEquiv M b hb (e, j)
        have hcol0 := congr_fun hsum col
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol0
        have hsplit : ∑ row : Fin (M * t + g), coeffs row * H row col =
            v e j * P.eval (pts e j) := by
          rw [Fin.sum_univ_add]
          have hshared : ∑ m : Fin g, coeffs (Fin.natAdd (M * t) m) * H (Fin.natAdd (M * t) m) col =
              v e j * (∑ m : Fin g, coeffs (Fin.natAdd (M * t) m) * (pts e j) ^ (t + m.1)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            simp only [H, col, blockVandermondeH_shared_apply]; ring
          have hloc : ∑ r : Fin (M * t), coeffs (Fin.castAdd g r) * H (Fin.castAdd g r) col =
              v e j * (∑ a : Fin t, coeffs (Fin.castAdd g (blockIdxEquiv M t ht (e, a))) *
                (pts e j) ^ a.1) := by
            rw [← Equiv.sum_comp (blockIdxEquiv M t ht), Fintype.sum_prod_type]
            rw [Finset.sum_eq_single e]
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro a _
              simp only [H, col, blockVandermondeH_local_apply, ↓reduceIte]; ring
            · intro e' _ he'
              apply Finset.sum_eq_zero; intro a _
              simp only [H, col, blockVandermondeH_local_apply, he', ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ e) h
          rw [hloc, hshared, ← mul_add]
          congr 1
          simp only [P, Polynomial.eval_add]
          rw [← Polynomial.coe_evalRingHom, map_sum, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        rw [hsplit] at hcol0
        exact (mul_eq_zero.mp hcol0).resolve_left (hv e j)
      have hP_zero : P = 0 := by
        by_contra hne
        have hsub : Finset.univ.image (pts e) ⊆ P.roots.toFinset := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          exact hP_eval j
        have h1 : b ≤ P.roots.card := by
          calc b = (Finset.univ.image (pts e)).card := by
                rw [Finset.card_image_of_injective _ (hpts_inj e), Finset.card_univ, Fintype.card_fin]
            _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
        have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        omega
      constructor
      · intro a
        have hc := congr_arg (fun Q : Polynomial F => Q.coeff a.1) hP_zero
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, map_sum] at hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
        have h2 : ∑ m : Fin g, (if a.1 = t + m.1 then coeffs (Fin.natAdd (M * t) m) else 0) = 0 :=
          Finset.sum_eq_zero (fun m _ => if_neg (by omega))
        rw [h2, add_zero] at hc
        rw [Finset.sum_eq_single a] at hc
        · simpa using hc
        · intro a' _ ha'; exact if_neg (fun h => ha' (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro m
        have hc := congr_arg (fun Q : Polynomial F => Q.coeff (t + m.1)) hP_zero
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_zero] at hc
        rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, map_sum] at hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
        have h1 : ∑ a : Fin t, (if t + m.1 = a.1 then
            coeffs (Fin.castAdd g (blockIdxEquiv M t ht (e, a))) else 0) = 0 :=
          Finset.sum_eq_zero (fun a _ => if_neg (by omega))
        rw [h1, zero_add] at hc
        rw [Finset.sum_eq_single m] at hc
        · simpa using hc
        · intro m' _ hm'; exact if_neg (fun h => hm' (Fin.ext (by omega)))
        · intro h; exact absurd (Finset.mem_univ m) h
    intro row
    by_cases hrow : row.1 < M * t
    · let r' : Fin (M * t) := ⟨row.1, hrow⟩
      let p := (blockIdxEquiv M t ht).symm r'
      have hrow_eq : row = Fin.castAdd g (blockIdxEquiv M t ht p) := by
        apply Fin.ext; simp [p, r']
      rw [hrow_eq]; exact (hblock p.1).1 p.2
    · let m : Fin g := ⟨row.1 - M * t, by omega⟩
      have hrow_eq : row = Fin.natAdd (M * t) m := by apply Fin.ext; simp [m]; omega
      rw [hrow_eq]; exact (hblock ⟨0, by omega⟩).2 m
  rw [← Matrix.rank_transpose, Matrix.rank]
  have hrange : LinearMap.range (Matrix.mulVecLin (Matrix.transpose H)) =
      Submodule.span F (Set.range (fun row : Fin (M * t + g) => fun col : Fin (M * b) => H row col)) := by
    rw [Matrix.range_mulVecLin]; rfl
  rw [hrange, finrank_span_eq_card hind, Fintype.card_fin]

/-- Global distance `≥ d` for `blockVandermondeH` whenever the evaluation hypergraph is
`(D, δ)`-dependency-free (backed by `vandermonde_depFree_distance`). -/
theorem blockVandermondeH_dist {F : Type*} [Field F] [DecidableEq F]
    {M r δ d : ℕ} (hparam : AdmissibleParams r δ d)
    (hb : 0 < paramB r δ) (ht : 0 < paramT δ)
    (pts : Fin M → Fin (paramB r δ) → F)
    (hpts_inj : ∀ e, Function.Injective (pts e))
    (hblock_inj : Function.Injective (fun e : Fin M => Finset.univ.image (pts e)))
    (hdep : IsDepFree (paramD d) δ (Finset.univ.image (fun e : Fin M => Finset.univ.image (pts e))))
    (v : Fin M → Fin (paramB r δ) → F) (hv : ∀ e j, v e j ≠ 0) :
    ∀ c ∈ kerSpace (blockVandermondeH (g := paramG δ d) hb ht pts v),
      c ≠ 0 → d ≤ hammingWeight c := by
  classical
  have hδ := hparam.hδ; have hd_lo := hparam.hd_lo
  set H := blockVandermondeH (g := paramG δ d) hb ht pts v
  intro c hc hc_ne
  set ℋ := Finset.univ.image (fun e : Fin M => Finset.univ.image (pts e))
  let toEdge : Fin M → ℋ := fun e => ⟨Finset.univ.image (pts e), Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩
  have htoEdge_bij : Function.Bijective toEdge :=
    ⟨fun e₁ e₂ h => hblock_inj (congr_arg Subtype.val h),
     fun ⟨_, hS⟩ => by rcases Finset.mem_image.mp hS with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩⟩
  let eqvE : Fin M ≃ ℋ := Equiv.ofBijective toEdge htoEdge_bij
  let vH : (e : ℋ) → F → F := fun e x =>
    if h : ∃ j : Fin (paramB r δ), pts (eqvE.symm e) j = x then v (eqvE.symm e) h.choose else 1
  let cH : (e : ℋ) → F → F := fun e x =>
    if h : ∃ j : Fin (paramB r δ), pts (eqvE.symm e) j = x then
      c (blockIdxEquiv M (paramB r δ) hb (eqvE.symm e, h.choose))
    else 0
  have hvH : ∀ (e : ℋ) (x : F), x ∈ e.1 → vH e x ≠ 0 := by
    intro e x hx
    have hex : ∃ j : Fin (paramB r δ), pts (eqvE.symm e) j = x := by
      have he_eq : e.1 = Finset.univ.image (pts (eqvE.symm e)) :=
        (congr_arg Subtype.val (eqvE.apply_symm_apply e)).symm
      rw [he_eq] at hx; rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    simp only [vH, hex, ↓reduceDIte]; exact hv _ _
  have hsuppH : ∀ (e : ℋ) (x : F), x ∉ e.1 → cH e x = 0 := by
    intro e x hx
    have hnot : ¬ ∃ j : Fin (paramB r δ), pts (eqvE.symm e) j = x := by
      rintro ⟨j, rfl⟩; apply hx
      have he_eq : e.1 = Finset.univ.image (pts (eqvE.symm e)) :=
        (congr_arg Subtype.val (eqvE.apply_symm_apply e)).symm
      rw [he_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    simp only [cH, hnot, ↓reduceDIte]
  have hHc0 : Matrix.mulVec H c = 0 := LinearMap.mem_ker.mp hc
  have hblock_sum : ∀ (e : ℋ) (m : ℕ),
      ∑ x ∈ e.1, vH e x * x ^ m * cH e x =
      ∑ j : Fin (paramB r δ),
        v (eqvE.symm e) j * (pts (eqvE.symm e) j) ^ m *
        c (blockIdxEquiv M (paramB r δ) hb (eqvE.symm e, j)) := by
    intro e m
    have he_eq : e.1 = Finset.univ.image (pts (eqvE.symm e)) :=
      (congr_arg Subtype.val (eqvE.apply_symm_apply e)).symm
    rw [he_eq, Finset.sum_image (fun j₁ _ j₂ _ h => hpts_inj _ h)]
    apply Finset.sum_congr rfl; intro j _
    have hex : ∃ j' : Fin (paramB r δ), pts (eqvE.symm e) j' = pts (eqvE.symm e) j := ⟨j, rfl⟩
    have hch : hex.choose = j := hpts_inj _ hex.choose_spec
    simp only [vH, cH, hex, ↓reduceDIte, hch]
  have hlocalH : ∀ (e : ℋ) (a : ℕ), a < paramT δ → ∑ x ∈ e.1, vH e x * x ^ a * cH e x = 0 := by
    intro e a ha; rw [hblock_sum]
    let e0 := eqvE.symm e
    let row := Fin.castAdd (paramG δ d) (blockIdxEquiv M (paramT δ) ht (e0, ⟨a, ha⟩))
    have hrow0 := congr_fun hHc0 row
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow0
    rw [← hrow0, ← Equiv.sum_comp (blockIdxEquiv M (paramB r δ) hb), Fintype.sum_prod_type]
    symm; rw [Finset.sum_eq_single e0]
    · apply Finset.sum_congr rfl; intro j _
      simp only [H, row, blockVandermondeH_local_apply, ↓reduceIte, e0]
    · intro e' _ he'; apply Finset.sum_eq_zero; intro j _
      simp only [H, row, blockVandermondeH_local_apply, Ne.symm he', ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ e0) h
  have hglobalH : ∀ m : ℕ, paramT δ ≤ m → m < paramD d →
      ∑ e : ℋ, ∑ x ∈ e.1, vH e x * x ^ m * cH e x = 0 := by
    intro m hmt hmD
    let m' : Fin (paramG δ d) := ⟨m - paramT δ, by unfold paramG; omega⟩
    let row := Fin.natAdd (M * paramT δ) m'
    have hrow0 := congr_fun hHc0 row
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow0
    rw [← hrow0, ← Equiv.sum_comp (blockIdxEquiv M (paramB r δ) hb), Fintype.sum_prod_type,
        ← Equiv.sum_comp eqvE]
    apply Finset.sum_congr rfl; intro e0 _
    rw [hblock_sum (eqvE e0) m, Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl; intro j _
    simp only [H, row, blockVandermondeH_shared_apply, m', show paramT δ + (m - paramT δ) = m by omega]
  have hcH_ne : ∃ (e : ℋ) (x : F), cH e x ≠ 0 := by
    have hex : ∃ col, c col ≠ 0 := by by_contra hall; push_neg at hall; exact hc_ne (funext hall)
    rcases hex with ⟨col, hcol⟩
    let p := (blockIdxEquiv M (paramB r δ) hb).symm col
    refine ⟨eqvE p.1, pts p.1 p.2, ?_⟩
    simp only [cH, Equiv.symm_apply_apply]
    have hex' : ∃ j : Fin (paramB r δ), pts p.1 j = pts p.1 p.2 := ⟨p.2, rfl⟩
    rw [dif_pos hex', hpts_inj p.1 hex'.choose_spec]
    have hp : (p.1, p.2) = p := Prod.eta p
    rw [hp, Equiv.apply_symm_apply]; exact hcol
  have hw_ge := vandermonde_depFree_distance hδ (by unfold paramD; omega) ℋ hdep vH hvH cH hsuppH hlocalH hglobalH hcH_ne
  have hw_eq : hammingWeight c = ∑ e : ℋ, (e.1.filter (fun x => cH e x ≠ 0)).card := by
    unfold hammingWeight; rw [← Equiv.sum_comp eqvE]
    have hcard_c : (Finset.univ.filter (fun col => c col ≠ 0)).card =
        ∑ e0 : Fin M, (Finset.univ.filter (fun j : Fin (paramB r δ) =>
          c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0)).card := by
      calc (Finset.univ.filter (fun col => c col ≠ 0)).card
          = ∑ col, if c col ≠ 0 then 1 else 0 := by simp [Finset.card_filter]
        _ = ∑ p : Fin M × Fin (paramB r δ), if c (blockIdxEquiv M (paramB r δ) hb p) ≠ 0 then 1 else 0 := by
            rw [← Equiv.sum_comp (blockIdxEquiv M (paramB r δ) hb)]
        _ = ∑ e0 : Fin M, ∑ j : Fin (paramB r δ),
              if c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0 then 1 else 0 := Fintype.sum_prod_type _
        _ = _ := by apply Finset.sum_congr rfl; intro e0 _; rw [Finset.card_filter]
    rw [hcard_c]; apply Finset.sum_congr rfl; intro e0 _
    have he_eq : (eqvE e0).1 = Finset.univ.image (pts e0) := rfl
    rw [he_eq, Finset.filter_image, Finset.card_image_of_injective _ (hpts_inj e0)]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cH, Equiv.symm_apply_apply]
    have hex' : ∃ j' : Fin (paramB r δ), pts e0 j' = pts e0 j := ⟨j, rfl⟩
    rw [dif_pos hex', hpts_inj e0 hex'.choose_spec]
  rw [hw_eq]
  have hD1 : paramD d + 1 = d := by unfold paramD; omega
  rw [← hD1]; exact hw_ge

/-- Local `(r, δ)`-recovery check for each block `e0` of `blockVandermondeH`. -/
theorem blockVandermondeH_local {F : Type*} [Field F] [DecidableEq F]
    {M r δ d : ℕ} (hb : 0 < paramB r δ) (ht : 0 < paramT δ) (hδ : 2 ≤ δ)
    (pts : Fin M → Fin (paramB r δ) → F) (hpts_inj : ∀ e, Function.Injective (pts e))
    (v : Fin M → Fin (paramB r δ) → F) (hv : ∀ e j, v e j ≠ 0) (e0 : Fin M) :
    let H := blockVandermondeH (g := paramG δ d) hb ht pts v
    let B := Finset.univ.image (fun j : Fin (paramB r δ) => blockIdxEquiv M (paramB r δ) hb (e0, j))
    ∃ (tB : ℕ) (LB : Matrix (Fin tB) (Fin (M * paramB r δ)) F),
      (∀ i : Fin tB, (fun col => LB i col) ∈ rowSpace H) ∧
      (∀ i col, col ∉ B → LB i col = 0) ∧
      (∀ c : Fin (M * paramB r δ) → F, (∀ col, col ∉ B → c col = 0) →
        Matrix.mulVec LB c = 0 → c ≠ 0 → δ ≤ hammingWeight c) := by
  classical
  intro H B
  let LB : Matrix (Fin (paramT δ)) (Fin (M * paramB r δ)) F :=
    Matrix.of fun a col => H (Fin.castAdd (paramG δ d) (blockIdxEquiv M (paramT δ) ht (e0, a))) col
  refine ⟨paramT δ, LB, ?_, ?_, ?_⟩
  · intro a
    exact Submodule.subset_span ⟨Fin.castAdd (paramG δ d) (blockIdxEquiv M (paramT δ) ht (e0, a)), rfl⟩
  · intro a col hcol
    rcases hp : (blockIdxEquiv M (paramB r δ) hb).symm col with ⟨e', j'⟩
    have hcol_eq : col = blockIdxEquiv M (paramB r δ) hb (e', j') := by
      rw [← hp, Equiv.apply_symm_apply]
    have hne : e0 ≠ e' := by
      intro heq; apply hcol
      rw [hcol_eq, ← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
    simp only [LB, Matrix.of_apply, H]
    rw [hcol_eq, blockVandermondeH_local_apply, if_neg hne]
  · intro c hc_supp hLB0 hc_ne
    by_contra hlt
    have hw_le : hammingWeight c ≤ paramT δ := by unfold paramT; omega
    let U : Finset F := (Finset.univ.filter (fun j : Fin (paramB r δ) =>
      c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0)).image (pts e0)
    have hU_le : U.card ≤ paramT δ := by
      have hsub : (Finset.univ.filter (fun j : Fin (paramB r δ) =>
          c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0)).image
          (fun j => blockIdxEquiv M (paramB r δ) hb (e0, j)) ⊆
          Finset.univ.filter (fun col => c col ≠ 0) := by
        intro col hcol; rcases Finset.mem_image.mp hcol with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hinj_c : Function.Injective (fun j : Fin (paramB r δ) =>
          blockIdxEquiv M (paramB r δ) hb (e0, j)) :=
        fun j₁ j₂ h => (Prod.mk.inj ((blockIdxEquiv M (paramB r δ) hb).injective h)).2
      calc U.card
          = (Finset.univ.filter (fun j : Fin (paramB r δ) =>
              c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0)).card :=
            Finset.card_image_of_injective _ (hpts_inj e0)
        _ = ((Finset.univ.filter (fun j : Fin (paramB r δ) =>
              c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0)).image
              (fun j => blockIdxEquiv M (paramB r δ) hb (e0, j))).card :=
            (Finset.card_image_of_injective _ hinj_c).symm
        _ ≤ hammingWeight c := Finset.card_le_card hsub
        _ ≤ paramT δ := hw_le
    let y : F → F := fun x =>
      if h : ∃ j : Fin (paramB r δ), pts e0 j = x then
        v e0 h.choose * c (blockIdxEquiv M (paramB r δ) hb (e0, h.choose))
      else 0
    have hy0 : ∀ x ∈ U, y x = 0 := by
      apply vandermonde_zero_of_card_le U hU_le y
      intro a ha
      have hrow0 := congr_fun hLB0 ⟨a, ha⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow0
      rw [← hrow0, Finset.sum_image (fun j₁ _ j₂ _ h => hpts_inj e0 h)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (paramB r δ) =>
          c (blockIdxEquiv M (paramB r δ) hb (e0, j)) ≠ 0),
          y (pts e0 j) * (pts e0 j) ^ a =
          ∑ j : Fin (paramB r δ),
            v e0 j * (pts e0 j) ^ a * c (blockIdxEquiv M (paramB r δ) hb (e0, j)) := by
        rw [Finset.sum_subset (Finset.filter_subset _ _)]
        · apply Finset.sum_congr rfl; intro j _
          have hex : ∃ j' : Fin (paramB r δ), pts e0 j' = pts e0 j := ⟨j, rfl⟩
          have hch : hex.choose = j := hpts_inj e0 hex.choose_spec
          simp only [y, hex, ↓reduceDIte, hch]; ring
        · intro j _ hj
          have hc0 : c (blockIdxEquiv M (paramB r δ) hb (e0, j)) = 0 := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          have hex : ∃ j' : Fin (paramB r δ), pts e0 j' = pts e0 j := ⟨j, rfl⟩
          have hch : hex.choose = j := hpts_inj e0 hex.choose_spec
          simp only [y, hex, ↓reduceDIte, hch, hc0, mul_zero, zero_mul]
      rw [h1, ← Equiv.sum_comp (blockIdxEquiv M (paramB r δ) hb), Fintype.sum_prod_type]
      symm; rw [Finset.sum_eq_single e0]
      · apply Finset.sum_congr rfl; intro j _
        simp only [LB, Matrix.of_apply, H, blockVandermondeH_local_apply, ↓reduceIte]
      · intro e' _ he'; apply Finset.sum_eq_zero; intro j _
        simp only [LB, Matrix.of_apply, H, blockVandermondeH_local_apply, Ne.symm he', ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e0) h
    apply hc_ne; funext col
    by_cases hmem : col ∈ B
    · rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      by_contra hne
      have hxU : pts e0 j ∈ U := Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      have h0 := hy0 (pts e0 j) hxU
      have hex : ∃ j' : Fin (paramB r δ), pts e0 j' = pts e0 j := ⟨j, rfl⟩
      have hch : hex.choose = j := hpts_inj e0 hex.choose_spec
      simp only [y, hex, ↓reduceDIte, hch] at h0
      exact hne ((mul_eq_zero.mp h0).resolve_left (hv e0 j))
    · exact hc_supp col hmem

/-- Blockwise self-orthogonality implies `H * H^* = 0` for `blockVandermondeH`:
if every block `e` satisfies `L_e L_e^* = 0`, `L_e G_e^* = 0`, `G_e L_e^* = 0`, and
`∑_e G_e G_e^* = 0`, then `H * frobConjTranspose q H = 0`. -/
theorem blockVandermondeH_selfOrth {F : Type*} [Field F] {q M b t g : ℕ}
    (hq : 1 ≤ q) (hb : 0 < b) (ht : 0 < t)
    (pts : Fin M → Fin b → F) (v : Fin M → Fin b → F)
    (hLL : ∀ e (a₁ a₂ : ℕ), a₁ < t → a₂ < t →
      ∑ j : Fin b, (v e j) ^ (q + 1) * (pts e j) ^ a₁ * (pts e j) ^ (q * a₂) = 0)
    (hLG : ∀ e (a m : ℕ), a < t → m < g →
      ∑ j : Fin b, (v e j) ^ (q + 1) * (pts e j) ^ a * (pts e j) ^ (q * (t + m)) = 0)
    (hGL : ∀ e (m a : ℕ), m < g → a < t →
      ∑ j : Fin b, (v e j) ^ (q + 1) * (pts e j) ^ (t + m) * (pts e j) ^ (q * a) = 0)
    (hGG : ∀ m₁ m₂ : ℕ, m₁ < g → m₂ < g →
      ∑ e : Fin M, ∑ j : Fin b, (v e j) ^ (q + 1) * (pts e j) ^ (t + m₁) * (pts e j) ^ (q * (t + m₂)) = 0) :
    blockVandermondeH (g := g) hb ht pts v *
      frobConjTranspose q (blockVandermondeH (g := g) hb ht pts v) = 0 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, frobConjTranspose, Matrix.of_apply, Matrix.zero_apply]
  rw [← Equiv.sum_comp (blockIdxEquiv M b hb), Fintype.sum_prod_type]
  have hterm_pow : ∀ (x y : F) (a c : ℕ),
      (x * y ^ a) * (x * y ^ c) ^ q = x ^ (q + 1) * y ^ a * y ^ (q * c) := by
    intro x y a c; rw [mul_pow, ← pow_mul, mul_comm c q, pow_succ]; ring
  by_cases hr₁ : r₁.1 < M * t <;> by_cases hr₂ : r₂.1 < M * t
  · rcases hp₁ : (blockIdxEquiv M t ht).symm ⟨r₁.1, hr₁⟩ with ⟨e₁, a₁⟩
    rcases hp₂ : (blockIdxEquiv M t ht).symm ⟨r₂.1, hr₂⟩ with ⟨e₂, a₂⟩
    have hr₁_eq : r₁ = Fin.castAdd g (blockIdxEquiv M t ht (e₁, a₁)) := by
      apply Fin.ext; simp only [Fin.val_castAdd, ← hp₁, Equiv.apply_symm_apply]
    have hr₂_eq : r₂ = Fin.castAdd g (blockIdxEquiv M t ht (e₂, a₂)) := by
      apply Fin.ext; simp only [Fin.val_castAdd, ← hp₂, Equiv.apply_symm_apply]
    rw [hr₁_eq, hr₂_eq]
    by_cases he : e₁ = e₂
    · rw [Finset.sum_eq_single e₁]
      · convert hLL e₁ a₁.1 a₂.1 a₁.isLt a₂.isLt using 2 with j
        simp only [blockVandermondeH_local_apply, ← he, ↓reduceIte]
        exact hterm_pow _ _ _ _
      · intro e _ hene; apply Finset.sum_eq_zero; intro j _
        simp only [blockVandermondeH_local_apply, Ne.symm hene, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    · apply Finset.sum_eq_zero; intro e _; apply Finset.sum_eq_zero; intro j _
      simp only [blockVandermondeH_local_apply]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) he
      · rw [zero_pow (Nat.ne_of_gt hq), mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  · rcases hp₁ : (blockIdxEquiv M t ht).symm ⟨r₁.1, hr₁⟩ with ⟨e₁, a₁⟩
    let m₂ : Fin g := ⟨r₂.1 - M * t, by omega⟩
    have hr₁_eq : r₁ = Fin.castAdd g (blockIdxEquiv M t ht (e₁, a₁)) := by
      apply Fin.ext; simp only [Fin.val_castAdd, ← hp₁, Equiv.apply_symm_apply]
    have hr₂_eq : r₂ = Fin.natAdd (M * t) m₂ := by apply Fin.ext; simp [m₂]; omega
    rw [hr₁_eq, hr₂_eq, Finset.sum_eq_single e₁]
    · convert hLG e₁ a₁.1 m₂.1 a₁.isLt m₂.isLt using 2 with j
      simp only [blockVandermondeH_local_apply, blockVandermondeH_shared_apply, ↓reduceIte]
      exact hterm_pow _ _ _ _
    · intro e _ hene; apply Finset.sum_eq_zero; intro j _
      simp only [blockVandermondeH_local_apply, blockVandermondeH_shared_apply, Ne.symm hene, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ e₁) h
  · let m₁ : Fin g := ⟨r₁.1 - M * t, by omega⟩
    rcases hp₂ : (blockIdxEquiv M t ht).symm ⟨r₂.1, hr₂⟩ with ⟨e₂, a₂⟩
    have hr₁_eq : r₁ = Fin.natAdd (M * t) m₁ := by apply Fin.ext; simp [m₁]; omega
    have hr₂_eq : r₂ = Fin.castAdd g (blockIdxEquiv M t ht (e₂, a₂)) := by
      apply Fin.ext; simp only [Fin.val_castAdd, ← hp₂, Equiv.apply_symm_apply]
    rw [hr₁_eq, hr₂_eq, Finset.sum_eq_single e₂]
    · convert hGL e₂ m₁.1 a₂.1 m₁.isLt a₂.isLt using 2 with j
      simp only [blockVandermondeH_local_apply, blockVandermondeH_shared_apply, ↓reduceIte]
      exact hterm_pow _ _ _ _
    · intro e _ hene; apply Finset.sum_eq_zero; intro j _
      simp only [blockVandermondeH_local_apply, blockVandermondeH_shared_apply, Ne.symm hene, ↓reduceIte,
        zero_pow (Nat.ne_of_gt hq), mul_zero]
    · intro h; exact absurd (Finset.mem_univ e₂) h
  · let m₁ : Fin g := ⟨r₁.1 - M * t, by omega⟩
    let m₂ : Fin g := ⟨r₂.1 - M * t, by omega⟩
    have hr₁_eq : r₁ = Fin.natAdd (M * t) m₁ := by apply Fin.ext; simp [m₁]; omega
    have hr₂_eq : r₂ = Fin.natAdd (M * t) m₂ := by apply Fin.ext; simp [m₂]; omega
    rw [hr₁_eq, hr₂_eq]
    convert hGG m₁.1 m₂.1 m₁.isLt m₂.isLt using 2 with e
    apply Finset.sum_congr rfl; intro j _
    simp only [blockVandermondeH_shared_apply]
    exact hterm_pow _ _ _ _

/-- Master constructor instantiating `HermitianStabilizerQLRC` from any `(D, δ)`-dependency-free
family of `M ≥ 2` disjoint `b`-blocks (`b = paramB r δ`) with nonzero weights `v` satisfying
global Hermitian self-orthogonality `H H^* = 0` and an exact weight-`d` non-stabilizer witness.
Directly backs Theorems 2, 3, 4(2), 5(1b, 1c), Corollary 1, and Proposition 1. -/
noncomputable def mkHermitianStabilizerQLRC
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q M r δ d : ℕ} (hparam : AdmissibleParams r δ d)
    (hcard : Fintype.card F = q ^ 2) (hM : 2 ≤ M)
    (hk_pos : 1 ≤ M * (r - paramT δ) - 2 * paramG δ d)
    (pts : Fin M → Fin (paramB r δ) → F)
    (hpts_inj : ∀ e, Function.Injective (pts e))
    (hblock_inj : Function.Injective (fun e : Fin M => Finset.univ.image (pts e)))
    (hdep : IsDepFree (paramD d) δ (Finset.univ.image (fun e : Fin M => Finset.univ.image (pts e))))
    (v : Fin M → Fin (paramB r δ) → F) (hv : ∀ e j, v e j ≠ 0)
    (hb : 0 < paramB r δ) (ht : 0 < paramT δ)
    (hselfOrth : blockVandermondeH (g := paramG δ d) hb ht pts v *
      frobConjTranspose q (blockVandermondeH (g := paramG δ d) hb ht pts v) = 0)
    (hexact : ∃ z ∈ kerSpace (blockVandermondeH (g := paramG δ d) hb ht pts v),
      hammingWeight z = d ∧ entrywisePow q z ∉ rowSpace (blockVandermondeH (g := paramG δ d) hb ht pts v)) :
    HermitianStabilizerQLRC F q (M * paramB r δ) (M * (r - paramT δ) - 2 * paramG δ d) r δ d :=
  let hδ := hparam.hδ; let hd_lo := hparam.hd_lo; let hd_hi := hparam.hd_hi
  let hD_le_b : paramT δ + paramG δ d ≤ paramB r δ := by unfold paramG paramD paramB paramT; omega
  let Bblock : Fin M → Finset (Fin (M * paramB r δ)) := fun e =>
    Finset.univ.image (fun j : Fin (paramB r δ) => blockIdxEquiv M (paramB r δ) hb (e, j))
  { hcard := hcard
    hk_pos := hk_pos
    hn_gt := by nlinarith
    mH := M * paramT δ + paramG δ d
    H := blockVandermondeH (g := paramG δ d) hb ht pts v
    hselfOrth := hselfOrth
    hdim := by
      rw [blockVandermondeH_rank (by omega) hb ht hD_le_b pts hpts_inj v hv]
      have h1 : M * paramB r δ = M * (r - paramT δ) + 2 * (M * paramT δ) := by
        unfold paramB paramT at *; zify [show δ - 1 ≤ r by omega]; ring
      omega
    hdist := blockVandermondeH_dist hparam hb ht pts hpts_inj hblock_inj hdep v hv
    hexact := hexact
    cover := Finset.univ.image Bblock
    hcover_union := by
      ext col; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      let p := (blockIdxEquiv M (paramB r δ) hb).symm col
      exact ⟨Bblock p.1, ⟨p.1, rfl⟩, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Equiv.apply_symm_apply _ _⟩⟩
    hcover_size := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨e0, _, rfl⟩
      exact (Finset.card_image_le).trans (by simp)
    hlocal := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨e0, _, rfl⟩
      exact blockVandermondeH_local hb ht hδ pts hpts_inj v hv e0
    hsingleton := disjoint_blocks_quantum_singleton hM hδ hd_lo hd_hi hk_pos }

/-- Master constructor instantiating `ClassicalLRC` (Corollary 2) from any `(D, δ)`-dependency-free
family of `M ≥ 2` disjoint `b`-blocks (`b = paramB r δ`) with nonzero weights `v`. -/
noncomputable def mkClassicalLRC
    {FQ : Type*} [Field FQ] [Fintype FQ] [DecidableEq FQ]
    {Q M r δ d : ℕ} (hparam : AdmissibleParams r δ d)
    (hcard : Fintype.card FQ = Q) (hM : 2 ≤ M)
    (pts : Fin M → Fin (paramB r δ) → FQ)
    (hpts_inj : ∀ e, Function.Injective (pts e))
    (hblock_inj : Function.Injective (fun e : Fin M => Finset.univ.image (pts e)))
    (hdep : IsDepFree (paramD d) δ (Finset.univ.image (fun e : Fin M => Finset.univ.image (pts e))))
    (v : Fin M → Fin (paramB r δ) → FQ) (hv : ∀ e j, v e j ≠ 0)
    (hb : 0 < paramB r δ) (ht : 0 < paramT δ) :
    ClassicalLRC FQ Q (M * paramB r δ) (M * r - paramG δ d) r δ d :=
  let hδ := hparam.hδ; let hd_lo := hparam.hd_lo; let hd_hi := hparam.hd_hi
  let hD_le_b : paramT δ + paramG δ d ≤ paramB r δ := by unfold paramG paramD paramB paramT; omega
  let Bblock : Fin M → Finset (Fin (M * paramB r δ)) := fun e =>
    Finset.univ.image (fun j : Fin (paramB r δ) => blockIdxEquiv M (paramB r δ) hb (e, j))
  { hcard := hcard
    hk_pos := by
      have hg_lt_r : paramG δ d < r := by unfold paramG paramD paramT; omega
      have : 2 * r ≤ M * r := Nat.mul_le_mul_right r hM
      omega
    hn_gt := by nlinarith
    mH := M * paramT δ + paramG δ d
    H := blockVandermondeH (g := paramG δ d) hb ht pts v
    hdim := by
      rw [blockVandermondeH_rank (by omega) hb ht hD_le_b pts hpts_inj v hv]
      have h1 : M * paramB r δ = M * r + M * paramT δ := by unfold paramB; ring
      have hg_le : paramG δ d ≤ M * r := by
        have hg_lt_r : paramG δ d < r := by unfold paramG paramD paramT; omega
        have : 2 * r ≤ M * r := Nat.mul_le_mul_right r hM
        omega
      omega
    hdist := blockVandermondeH_dist hparam hb ht pts hpts_inj hblock_inj hdep v hv
    cover := Finset.univ.image Bblock
    hcover_union := by
      ext col; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      let p := (blockIdxEquiv M (paramB r δ) hb).symm col
      exact ⟨Bblock p.1, ⟨p.1, rfl⟩, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Equiv.apply_symm_apply _ _⟩⟩
    hcover_size := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨e0, _, rfl⟩
      exact (Finset.card_image_le).trans (by simp)
    hlocal := fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨e0, _, rfl⟩
      exact blockVandermondeH_local hb ht hδ pts hpts_inj v hv e0
    hsingleton := disjoint_blocks_classical_singleton hM hδ hd_lo hd_hi }

/-- Theorem 2 Step 2 monomial count: The L-shaped monomial index set
`{(a, c) ∈ Fin D × Fin D | a < t ∨ c < t}` has exact cardinality `2 * t * D - t ^ 2`. -/
theorem thm_bridge_monomial_count {t D : ℕ} (htD : t ≤ D) :
    (Finset.univ.filter (fun p : Fin D × Fin D => p.1.1 < t ∨ p.2.1 < t)).card =
      2 * t * D - t ^ 2 := by
  let L := Finset.univ.filter (fun p : Fin D × Fin D => p.1.1 < t ∨ p.2.1 < t)
  let R := Finset.univ.filter (fun p : Fin D × Fin D => ¬(p.1.1 < t ∨ p.2.1 < t))
  have hsum : L.card + R.card = D * D := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D × Fin D)))
      (p := fun p : Fin D × Fin D => p.1.1 < t ∨ p.2.1 < t)
    simpa [L, R, Fintype.card_prod, Fintype.card_fin] using h
  have hR : R.card = (D - t) * (D - t) := by
    let f : Fin (D - t) × Fin (D - t) → Fin D × Fin D :=
      fun p => (⟨t + p.1.1, by omega⟩, ⟨t + p.2.1, by omega⟩)
    have hf_inj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : t + a₁.1 = t + a₂.1 := congr_arg (fun p => p.1.1) h
      have h2 : t + b₁.1 = t + b₂.1 := congr_arg (fun p => p.2.1) h
      exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2))
    have hR_eq : R = Finset.univ.image f := by
      ext ⟨a, c⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
        Finset.mem_image, f]
      constructor
      · rintro ⟨ha, hc⟩
        refine ⟨(⟨a.1 - t, by omega⟩, ⟨c.1 - t, by omega⟩), ?_⟩
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · rintro ⟨⟨a', c'⟩, h⟩
        have h1 := congr_arg (fun p => p.1.1) h
        have h2 := congr_arg (fun p => p.2.1) h
        dsimp at h1 h2; omega
    rw [hR_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
  rw [hR] at hsum
  have hsq : (D - t) * (D - t) + (2 * t * D - t ^ 2) = D * D := by
    zify [htD, show t ^ 2 ≤ 2 * t * D by nlinarith]; ring
  change L.card = 2 * t * D - t ^ 2
  linarith

/-- Corollary 1 Bertrand prime selection: For every `b ≥ 1` and `q ≥ 2 * b`, there exists a prime
`P` with `q^2 / (2 * b) < P ≤ q^2 / b` and `b * P ≤ q^2`. -/
theorem cor_s2_bertrand_prime {b q : ℕ} (hb : 1 ≤ b) (hq : 2 * b ≤ q) :
    ∃ P : ℕ, Nat.Prime P ∧ q ^ 2 / (2 * b) < P ∧ P ≤ q ^ 2 / b ∧ b * P ≤ q ^ 2 := by
  have hn : q ^ 2 / (2 * b) ≠ 0 := by
    have h1 : 2 * b ≤ q ^ 2 := by nlinarith
    exact Nat.ne_of_gt (Nat.div_pos h1 (by omega))
  obtain ⟨P, hP_prime, hP_gt, hP_le⟩ := Nat.exists_prime_lt_and_le_two_mul (q ^ 2 / (2 * b)) hn
  have h2mul : 2 * (q ^ 2 / (2 * b)) ≤ q ^ 2 / b := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < b)]
    have h1 : (2 * b) * (q ^ 2 / (2 * b)) ≤ q ^ 2 := Nat.mul_div_le (q ^ 2) (2 * b)
    linarith
  have hP_le' : P ≤ q ^ 2 / b := hP_le.trans h2mul
  have hbP : b * P ≤ q ^ 2 := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp hP_le'
  exact ⟨P, hP_prime, hP_gt, hP_le', hbP⟩

/-- Theorem 3 multi-shift averaging lemma: Given a nonempty finite shift space `Ω` and a
bad-count function `bad : Ω → ℕ` with average `∑ ω, bad ω ≤ B_avg * |Ω|`, there exists a
shift choice `ω ∈ Ω` with `bad ω ≤ B_avg`. -/
theorem thm_s3_multishift_averaging {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (bad : Ω → ℕ) (B_avg : ℕ)
    (hsum : ∑ ω : Ω, bad ω ≤ B_avg * Fintype.card Ω) :
    ∃ ω : Ω, bad ω ≤ B_avg := by
  by_contra hall
  push_neg at hall
  have hgt : B_avg * Fintype.card Ω < ∑ ω : Ω, bad ω := by
    calc B_avg * Fintype.card Ω
        = ∑ _ω : Ω, B_avg := by simp [mul_comm]
      _ < ∑ ω : Ω, bad ω := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => hall ω)
  omega

/-! ### 7. Proposition 1 Steps 1–2 (Planted Rotation & Greedy Inductive Existence) -/

/-- Proposition 1 Step 1 (Finite counting existence of planted rotation `A ∈ Ω`):
If the sum of cardinalities of forbidden subsets `Forb p ⊆ Ω` over all bad patterns `p ∈ Bad`
is strictly less than `|Ω|`, then there exists `A ∈ Ω` avoiding every `Forb p`. -/
theorem prop_paired_planted_exists {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (Bad : Finset ι) (Forb : ι → Finset Ω)
    (hlt : ∑ p ∈ Bad, (Forb p).card < Fintype.card Ω) :
    ∃ A : Ω, ∀ p ∈ Bad, A ∉ Forb p := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ : Finset Ω) ⊆ Bad.biUnion Forb := by
    intro A _
    rcases hall A with ⟨p, hp, hA⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, hA⟩
  have hle : Fintype.card Ω ≤ ∑ p ∈ Bad, (Forb p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

/-- Proposition 1 Step 1 (Both-halves-active pair distance):
For a rigid pair `(L, G₀)` and `(L, A G₀)` where `L` has local distance `≥ δ`, if `A` maps
nonzero local codewords of weight `≤ D - δ` disjointly from `-G₀(ker L \ {0})_{≤ D - δ}`,
then every codeword `(c₁, c₂)` with both halves nonzero satisfying `L c₁ = 0`, `L c₂ = 0`,
and `G₀ c₁ + A G₀ c₂ = 0` has combined Hamming weight `≥ D + 1`. -/
theorem prop_paired_both_halves_dist {F : Type*} [Field F] [DecidableEq F]
    {b t g D δ : ℕ} (L : Matrix (Fin t) (Fin b) F) (G₀ : Matrix (Fin g) (Fin b) F)
    (A : Matrix (Fin g) (Fin g) F)
    (hL_dist : ∀ c : Fin b → F, Matrix.mulVec L c = 0 → c ≠ 0 → δ ≤ hammingWeight c)
    (hA_disj : ∀ c₁ c₂ : Fin b → F,
      Matrix.mulVec L c₁ = 0 → Matrix.mulVec L c₂ = 0 →
      c₁ ≠ 0 → c₂ ≠ 0 →
      hammingWeight c₁ ≤ D - δ → hammingWeight c₂ ≤ D - δ →
      Matrix.mulVec G₀ c₁ + Matrix.mulVec (A * G₀) c₂ ≠ 0)
    (c₁ c₂ : Fin b → F) (hL1 : Matrix.mulVec L c₁ = 0) (hL2 : Matrix.mulVec L c₂ = 0)
    (hG : Matrix.mulVec G₀ c₁ + Matrix.mulVec (A * G₀) c₂ = 0)
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) :
    D + 1 ≤ hammingWeight c₁ + hammingWeight c₂ := by
  by_contra hlt
  have hw1 : δ ≤ hammingWeight c₁ := hL_dist c₁ hL1 hc1
  have hw2 : δ ≤ hammingWeight c₂ := hL_dist c₂ hL2 hc2
  exact hA_disj c₁ c₂ hL1 hL2 hc1 hc2 (by omega) (by omega) hG

/-- Proposition 1 Step 2 (Greedy inductive existence of `R₁, ..., R_M ∈ Ω`):
If at every step `m < M`, for every already-chosen prefix `R : Fin m → Ω`, the forbidden
set `Bad m R ⊆ Ω` has cardinality `< |Ω|` (certified by `prop_paired_union_bound` giving
`≤ (1/2) * |Ω|`), then there exists a full sequence `R : Fin M → Ω` avoiding `Bad` at every step. -/
theorem prop_paired_greedy_exists {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : ℕ) (Bad : (m : ℕ) → (Fin m → Ω) → Finset Ω)
    (hbad : ∀ (m : ℕ) (_hm : m < M) (pref : Fin m → Ω), (Bad m pref).card < Fintype.card Ω) :
    ∃ R : Fin M → Ω, ∀ (m : ℕ) (hm : m < M),
      R ⟨m, hm⟩ ∉ Bad m (fun i : Fin m => R ⟨i.1, lt_trans i.isLt hm⟩) := by
  -- Prove by induction on `k ≤ M` that a valid prefix of length `k` exists
  suffices ∀ k (hk : k ≤ M),
      ∃ R : Fin k → Ω, ∀ (m : ℕ) (hm : m < k),
        R ⟨m, hm⟩ ∉ Bad m (fun i : Fin m => R ⟨i.1, lt_trans i.isLt hm⟩) by
    exact this M le_rfl
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ k ih =>
    intro hk
    obtain ⟨R, hR⟩ := ih (Nat.le_of_succ_le hk)
    have hlt := hbad k (by omega) R
    have hex : ∃ x : Ω, x ∉ Bad k R := by
      by_contra hall; push_neg at hall
      have hsub : (Finset.univ : Finset Ω) ⊆ Bad k R := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle; omega
    obtain ⟨x, hx⟩ := hex
    let R' : Fin (k + 1) → Ω := fun i => if h : i.1 < k then R ⟨i.1, h⟩ else x
    refine ⟨R', fun m hm => ?_⟩
    by_cases hmk : m < k
    · have h1 : R' ⟨m, hm⟩ = R ⟨m, hmk⟩ := by simp [R', hmk]
      have h2 : (fun i : Fin m => R' ⟨i.1, lt_trans i.isLt hm⟩) =
          (fun i : Fin m => R ⟨i.1, lt_trans i.isLt hmk⟩) := by
        funext i; simp [R', lt_trans i.isLt hmk]
      rw [h1, h2]; exact hR m hmk
    · have hmeq : m = k := by omega
      subst hmeq
      have h1 : R' ⟨m, hm⟩ = x := by simp [R']
      have h2 : (fun i : Fin m => R' ⟨i.1, lt_trans i.isLt hm⟩) = R := by
        funext i; simp [R', i.isLt]
      rw [h1, h2]; exact hx

/-! ### 8. Theorem 3: Mod-`P` Minor Preservation & Zero-Wraparound `IsDepFree (4δ - 1) δ` -/

/-- Theorem 3 mod-`P` minor preservation: If an integer square matrix `M` has nonzero
determinant and prime `P > |det M|`, then the mod-`P` reduction of `M` is nonsingular. -/
theorem modP_det_ne_zero {k P : ℕ} [Fact (Nat.Prime P)]
    (M : Matrix (Fin k) (Fin k) ℤ) (hdet : M.det ≠ 0) (hP : M.det.natAbs < P) :
    (M.map (Int.castRingHom (ZMod P))).det ≠ 0 := by
  change ((Int.castRingHom (ZMod P)).mapMatrix M).det ≠ 0
  rw [← RingHom.map_det]
  intro h0
  rw [Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hdvd : P ∣ M.det.natAbs := Int.natCast_dvd.mp h0
  have hpos : 0 < M.det.natAbs := Int.natAbs_pos.mpr hdet
  have hle : P ≤ M.det.natAbs := Nat.le_of_dvd hpos hdvd
  omega

/-- Theorem 3 zero-wraparound integer lift for 3-APs: If `a, b, c < P / 4` (with `4 ≤ P`)
and `(a : ZMod P) + (b : ZMod P) = 2 * (c : ZMod P)`, then `a + b = 2 * c` in `ℕ`. -/
theorem zero_wraparound_lift_3ap {P a b c : ℕ} (hP : 4 ≤ P)
    (ha : a < P / 4) (hb : b < P / 4) (hc : c < P / 4)
    (hmod : (a : ZMod P) + (b : ZMod P) = 2 * (c : ZMod P)) :
    a + b = 2 * c := by
  have hcast : ((a + b : ℕ) : ZMod P) = ((2 * c : ℕ) : ZMod P) := by
    push_cast; exact hmod
  have hmodEq : (a + b) % P = (2 * c) % P := by
    exact (ZMod.natCast_eq_natCast_iff' (a + b) (2 * c) P).mp hcast
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmodEq
  exact hmodEq

/-- Theorem 3 `(4δ - 1, δ)`-dependency-freeness: Any `b`-uniform hypergraph `ℋ` in which
(i) distinct edges intersect in `< δ` vertices (ruling out 2-edge dependencies), and
(ii) no 3 distinct edges admit subsets `U_0, U_1, U_2` of sizes `≥ δ` with `∑ |U_a| ≤ 4δ - 1`
and every vertex covered `≥ 2` times (ruled out by Lemma 2's rational annihilator + zero-wraparound
Behrend 3-AP-freeness, or at `δ = 3` by `delta3_shift_free_c2_ne_c3`), is `(4δ - 1, δ)`-dependency-free. -/
theorem thm_s3_isDepFree {V : Type*} [DecidableEq V] {δ : ℕ} (hδ : 2 ≤ δ)
    (ℋ : Finset (Finset V))
    (hpair : ∀ e₁ ∈ ℋ, ∀ e₂ ∈ ℋ, e₁ ≠ e₂ → (e₁ ∩ e₂).card < δ)
    (htriple : ¬ ∃ (S : Fin 3 → Finset V) (U : Fin 3 → Finset V),
      Function.Injective S ∧ (∀ a, S a ∈ ℋ) ∧ (∀ a, U a ⊆ S a) ∧
      (∀ a, δ ≤ (U a).card) ∧ (∑ a : Fin 3, (U a).card) ≤ 4 * δ - 1 ∧
      (∀ v, (∃ a, v ∈ U a) → 2 ≤ (Finset.univ.filter (fun a => v ∈ U a)).card)) :
    IsDepFree (4 * δ - 1) δ ℋ := by
  rintro ⟨u, hu2, S, U, hS_inj, hS_mem, hU_sub, hU_ge, hsum_le, hcov2⟩
  have hu_le : u ≤ 3 := by
    have h1 : δ * u ≤ ∑ a : Fin u, (U a).card := by
      calc δ * u = ∑ _a : Fin u, δ := by simp [mul_comm]
        _ ≤ ∑ a : Fin u, (U a).card := Finset.sum_le_sum (fun a _ => hU_ge a)
    by_contra hgt
    have h4 : 4 * δ ≤ δ * u := by nlinarith
    omega
  have hu_cases : u = 2 ∨ u = 3 := by omega
  rcases hu_cases with rfl | rfl
  · -- `u = 2`: ruled out by `hpair`
    have hsub : U 0 ⊆ S 0 ∩ S 1 := by
      intro v hv
      have h2 := hcov2 v ⟨0, hv⟩
      have hv1 : v ∈ U 1 := by
        by_contra hnot
        have hsub0 : Finset.univ.filter (fun a : Fin 2 => v ∈ U a) ⊆ {0} := by
          intro a ha
          have ha_mem := (Finset.mem_filter.mp ha).2
          fin_cases a
          · exact Finset.mem_singleton_self 0
          · exact absurd ha_mem hnot
        have hle := Finset.card_le_card hsub0
        simp at hle; omega
      exact Finset.mem_inter.mpr ⟨hU_sub 0 hv, hU_sub 1 hv1⟩
    have hne : S 0 ≠ S 1 := fun h => absurd (hS_inj h) (by decide)
    have hlt := hpair (S 0) (hS_mem 0) (S 1) (hS_mem 1) hne
    have hge : δ ≤ (S 0 ∩ S 1).card := (hU_ge 0).trans (Finset.card_le_card hsub)
    omega
  · -- `u = 3`: ruled out by `htriple`
    exact htriple ⟨S, U, hS_inj, hS_mem, hU_sub, hU_ge, hsum_le, hcov2⟩

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
