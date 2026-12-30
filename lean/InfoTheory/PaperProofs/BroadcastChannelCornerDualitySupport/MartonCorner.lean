import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.CornerDualityPartC
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Theorem 2(c) (`thm:duality`): Exact Marton Corner, Minimax Duality, Closure Invariance, and Carathéodory Bounds

Proves:
1. **Finite-dimensional Hahn–Banach minimax** (`mTilde_eq_mStar`): on the compact convex slice
   `K_p ⊆ ℝ × ℝ`, `sup_{(y₁, y₂) ∈ K_p} min(y₁, y₂ + f₁₂(p)) = min_{λ ∈ [0, 1]} Ψ_p(λ)`,
   avoiding weak-* topology and external Sion axioms.
2. **Direct Carathéodory boundary attainment** (`caratheodory_simplex_attained`,
   `caratheodory_pair_attained`): `|V| ≤ |X|` for `Vex(f₂K)` and `|W| ≤ |X| + 1` for `m*(p)`.
3. **Theorem 2(c)** (`corner_duality_part_c`):
   - `cornerMarton W = max_{p ∈ P₁*} m*(p)`;
   - Closure invariance: `(C₁ W, cornerMarton W)` lies in the pre-closure Marton region;
   - `U = K` is without loss of generality, with `|U| = |K|`, `|W| ≤ |X| + 1`, `|V| ≤ |X|`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-! ### Finite-dimensional Carathéodory cardinality reduction on a supporting hyperplane -/

/-- If `z ∈ convexHull ℝ S` in a finite-dimensional real vector space `E`, and `z` is a boundary
point in the sense that all of `S` satisfies `L₁(s) = c₁` while there exists a linear functional
`L₂` not proportional to `L₁` with `L₂(s) ≤ L₂(z)` for all `s ∈ S`, then `z` is a convex
combination of at most `finrank ℝ E - 1` points of `S` (provided `2 ≤ finrank ℝ E`). -/
lemma caratheodory_two_hyperplanes {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {z : E} (hz : z ∈ convexHull ℝ S)
    (L₁ L₂ : E →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ)
    (hL₁ : ∀ s ∈ S, L₁ s = c₁)
    (hL₂ : ∀ s ∈ S, L₂ s ≤ c₂)
    (hz₂ : L₂ z = c₂)
    (hL₁_ne : L₁ ≠ 0)
    (hindep : ∀ α : ℝ, L₂ ≠ α • L₁) :
    ∃ (t : Finset E), (↑t : Set E) ⊆ S ∧ t.card ≤ Module.finrank ℝ E - 1 ∧
      z ∈ convexHull ℝ (↑t : Set E) := by
  classical
  -- Step 1: z lies in convexHull ℝ (S ∩ {s | L₂ s = c₂})
  have hz_face : z ∈ convexHull ℝ (S ∩ { s | L₂ s = c₂ }) := by
    rw [convexHull_eq_union] at hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨t, hts, -, hzt⟩ := hz
    rw [Finset.convexHull_eq] at hzt
    obtain ⟨w, hw0, hw1, hcomb⟩ := hzt
    -- Restrict to active points {s ∈ t | w s > 0}
    let t' := t.filter fun s => 0 < w s
    have ht'_sub : (↑t' : Set E) ⊆ S ∩ { s | L₂ s = c₂ } := by
      intro s hs
      have hst : s ∈ t := (Finset.mem_filter.mp hs).1
      have hws : 0 < w s := (Finset.mem_filter.mp hs).2
      refine ⟨hts hst, ?_⟩
      -- If L₂ s < c₂, then ∑_{u ∈ t} w u * L₂ u < c₂, contradicting L₂ z = c₂!
      by_contra hne
      have hlt : L₂ s < c₂ := lt_of_le_of_ne (hL₂ s (hts hst)) hne
      have hsum_lt : ∑ u ∈ t, w u * L₂ u < ∑ u ∈ t, w u * c₂ :=
        Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hL₂ u (hts hu)) (hw0 u hu))
          ⟨s, hst, mul_lt_mul_of_pos_left hlt hws⟩
      have hLz : L₂ z = ∑ u ∈ t, w u * L₂ u := by
        rw [← hcomb]
        simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul, id]
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
      linarith
    have hw1' : ∑ u ∈ t', w u = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
      have hle : w u ≤ 0 := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hu, h⟩))
      exact le_antisymm hle (hw0 u hu)
    have hcomb' : t'.centerMass w id = z := by
      rw [← hcomb]
      simp only [Finset.centerMass, hw1, hw1', inv_one, one_smul, id]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
      have hle : w u ≤ 0 := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hu, h⟩))
      rw [le_antisymm hle (hw0 u hu), zero_smul]
    have hz' : z ∈ convexHull ℝ (↑t' : Set E) := by
      rw [Finset.convexHull_eq]
      exact ⟨w, fun u hu => hw0 u (Finset.mem_filter.mp hu).1, hw1', hcomb'⟩
    exact convexHull_mono ht'_sub hz'
  -- Step 2: Apply Carathéodory on S ∩ {s | L₂ s = c₂} to get affinely independent t
  rw [convexHull_eq_union] at hz_face
  simp only [Set.mem_iUnion, exists_prop] at hz_face
  obtain ⟨t, hts, hind, hzt⟩ := hz_face
  refine ⟨t, hts.trans Set.inter_subset_left, ?_, hzt⟩
  -- Step 3: Bound t.card ≤ finrank E - 1 because differences lie in ker L₁ ∩ ker L₂
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · -- Map (t.erase x₀) into K := LinearMap.ker L₁ ⊓ LinearMap.ker L₂ via x ↦ x - x₀
    let K : Submodule ℝ E := LinearMap.ker L₁ ⊓ LinearMap.ker L₂
    have hmemK : ∀ x ∈ t, x - x₀ ∈ K := fun x hx => by
      refine ⟨?_, ?_⟩
      · change L₁ (x - x₀) = 0
        rw [map_sub, hL₁ x (hts hx).1, hL₁ x₀ (hts hx₀).1, sub_self]
      · change L₂ (x - x₀) = 0
        rw [map_sub, (hts hx).2, (hts hx₀).2, sub_self]
    -- Linearly independent family of size t.card - 1 inside K
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : t → E) ⟨x₀, hx₀⟩).1 hind
    let f : { x : t // x ≠ ⟨x₀, hx₀⟩ } → K := fun x => ⟨(x.1 : E) - x₀, hmemK x.1.1 x.1.2⟩
    have hf_lin : LinearIndependent ℝ f := by
      have hcomp : (K.subtype ∘ f) = fun x : { x : t // x ≠ ⟨x₀, hx₀⟩ } => (x.1 : E) -ᵥ x₀ := rfl
      exact LinearIndependent.of_comp K.subtype (by rwa [hcomp])
    have hcard_le_K : Fintype.card { x : t // x ≠ ⟨x₀, hx₀⟩ } ≤ Module.finrank ℝ K :=
      hf_lin.fintype_card_le_finrank
    have hcard_eq : Fintype.card { x : t // x ≠ ⟨x₀, hx₀⟩ } = t.card - 1 := by
      simp [Fintype.card_subtype_compl, Fintype.card_coe]
    -- Show finrank K + 2 ≤ finrank E (since L₁ and L₂ are linearly independent functionals)
    have hL12 : Module.finrank ℝ K + 2 ≤ Module.finrank ℝ E := by
      -- Map E →ₗ[ℝ] (ℝ × ℝ) via x ↦ (L₁ x, L₂ x) has kernel K and is surjective!
      let φ : E →ₗ[ℝ] ℝ × ℝ := L₁.prod L₂
      have hker : LinearMap.ker φ = K := LinearMap.ker_prod L₁ L₂
      have hsurj : LinearMap.range φ = ⊤ := by
        -- If range φ ≠ ⊤, its finrank is ≤ 1; since L₁ ≠ 0, some (a, b) with a ≠ 0 is in range φ,
        -- and all (L₁ x, L₂ x) are proportional to (a, b), contradicting hindep!
        by_contra hne
        have hlt : Module.finrank ℝ (LinearMap.range φ) < Module.finrank ℝ (ℝ × ℝ) := by
          have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
          rwa [finrank_top] at h
        have hfr2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
        rw [hfr2] at hlt
        -- Find e₁ with L₁ e₁ ≠ 0
        have hex1 : ∃ e₁ : E, L₁ e₁ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hL₁_ne (LinearMap.ext fun x => hall x)
        obtain ⟨e₁, he₁⟩ := hex1
        let α := L₂ e₁ / L₁ e₁
        -- Show L₂ = α • L₁, contradiction!
        apply hindep α
        refine LinearMap.ext fun x => ?_
        -- Vectors φ e₁ and φ x lie in range φ of finrank ≤ 1, hence linearly dependent
        have hnotind : ¬ LinearIndependent ℝ ![φ e₁, φ x] := by
          intro hli
          have hsub : ∀ i : Fin 2, ![φ e₁, φ x] i ∈ LinearMap.range φ := fun i => by
            fin_cases i
            · exact ⟨e₁, rfl⟩
            · exact ⟨x, rfl⟩
          let g : Fin 2 → LinearMap.range φ := fun i => ⟨![φ e₁, φ x] i, hsub i⟩
          have hg : LinearIndependent ℝ g := LinearIndependent.of_comp (LinearMap.range φ).subtype hli
          have hle := hg.fintype_card_le_finrank
          simp at hle
          omega
        rw [Fintype.not_linearIndependent_iff] at hnotind
        obtain ⟨c, hcsum, ⟨i, hi⟩⟩ := hnotind
        rw [Fin.sum_univ_two] at hcsum
        have h1 := congr_arg Prod.fst hcsum
        have h2 := congr_arg Prod.snd hcsum
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero,
          smul_eq_mul, φ, LinearMap.prod_apply] at h1 h2
        have hc1_ne : c 1 ≠ 0 := by
          intro hc1
          rw [hc1, zero_mul, add_zero] at h1
          have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right he₁
          fin_cases i
          · exact hi hc0
          · exact hi hc1
        have hcalc : c 1 * (L₂ x - α * L₁ x) = 0 := by
          dsimp only [α]
          have h2' : c 1 * L₂ x = -(c 0 * L₂ e₁) := eq_neg_of_add_eq_zero_right h2
          have h1' : c 1 * L₁ x = -(c 0 * L₁ e₁) := eq_neg_of_add_eq_zero_right h1
          calc c 1 * (L₂ x - (L₂ e₁ / L₁ e₁) * L₁ x)
              = c 1 * L₂ x - (L₂ e₁ / L₁ e₁) * (c 1 * L₁ x) := by ring
            _ = -(c 0 * L₂ e₁) - (L₂ e₁ / L₁ e₁) * (-(c 0 * L₁ e₁)) := by rw [h2', h1']
            _ = 0 := by field_simp [he₁]; ring
        have hzero := (mul_eq_zero.mp hcalc).resolve_left hc1_ne
        simp only [LinearMap.smul_apply, smul_eq_mul]
        linarith
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hker, hsurj, finrank_top] at hrk
      have hfr2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      omega
    omega

/-- Supporting hyperplane for a boundary point of a compact convex set inside an affine hyperplane
`{ u | L₁ u = c₁ }`: if `z ∈ K = convexHull ℝ S` and for every `ε > 0` there is `d` with
`L₁ d = 0` and `z + ε • d ∉ K`, then there exists `L₂` not proportional to `L₁` maximizing at `z`. -/
lemma exists_supporting_functional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {S : Set E} {z d : E} (hK_comp : IsCompact (convexHull ℝ S))
    (hz : z ∈ convexHull ℝ S)
    (L₁ : E →ₗ[ℝ] ℝ) (c₁ : ℝ) (hL₁ : ∀ s ∈ S, L₁ s = c₁)
    (hd0 : L₁ d = 0)
    (hnot : ∀ ε : ℝ, 0 < ε → z + ε • d ∉ convexHull ℝ S) :
    ∃ (L₂ : E →ₗ[ℝ] ℝ) (c₂ : ℝ),
      (∀ s ∈ S, L₂ s ≤ c₂) ∧ L₂ z = c₂ ∧ (∀ α : ℝ, L₂ ≠ α • L₁) := by
  classical
  -- For each n : ℕ, separate convexHull ℝ S from z + (1/(n+1)) • d via geometric_hahn_banach_closed_point
  have hK_conv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hK_closed : IsClosed (convexHull ℝ S) := hK_comp.isClosed
  have hsep : ∀ n : ℕ, ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧
      (∀ u ∈ convexHull ℝ S, f u ≤ f (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d)) ∧
      f z < f (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d) := fun n => by
    obtain ⟨f, u, hfu, hlt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed
      (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    have hf_ne : f ≠ 0 := by
      intro h0; subst h0; simp at hfu hlt; linarith [hfu z hz]
    have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    let g : StrongDual ℝ E := (‖f‖⁻¹) • f
    refine ⟨g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'], ?_, ?_⟩
    · intro x hx
      have hx_lt := hfu x hx
      show ‖f‖⁻¹ * f x ≤ ‖f‖⁻¹ * f (z + (1 / ((n : ℝ) + 1)) • d)
      exact mul_le_mul_of_nonneg_left (le_trans hx_lt.le hlt.le) (inv_nonneg.mpr hnorm_pos.le)
    · show ‖f‖⁻¹ * f z < ‖f‖⁻¹ * f (z + (1 / ((n : ℝ) + 1)) • d)
      exact mul_lt_mul_of_pos_left (lt_trans (hfu z hz) hlt) (inv_pos.mpr hnorm_pos)
  choose f hfnorm hfle hflt using hsep
  -- Extract convergent subsequence on the unit sphere in the finite-dimensional space StrongDual ℝ E
  have hsphere_comp : IsCompact (Metric.sphere (0 : StrongDual ℝ E) 1) :=
    isCompact_sphere 0 1
  obtain ⟨fstar, hfstar_mem, φ, hφ_mono, hφ_lim⟩ :=
    hsphere_comp.tendsto_subseq (fun n => by rw [Metric.mem_sphere, dist_zero_right]; exact hfnorm n)
  have hfd_pos : ∀ n, 0 < f n d := fun n => by
    have h := hflt n
    rw [map_add, map_smul, smul_eq_mul] at h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  -- Limit satisfies fstar u ≤ fstar z for all u ∈ S, and fstar d ≥ 0
  have hfstar_le : ∀ s ∈ S, fstar s ≤ fstar z := fun s hs => by
    have hs_ch : s ∈ convexHull ℝ S := subset_convexHull ℝ S hs
    have hlhs : Filter.Tendsto (fun n => f (φ n) s) Filter.atTop (𝓝 (fstar s)) :=
      (ContinuousLinearMap.apply ℝ ℝ s).continuous.continuousAt.tendsto.comp hφ_lim
    have h1 : Filter.Tendsto (fun n => f (φ n) z) Filter.atTop (𝓝 (fstar z)) :=
      (ContinuousLinearMap.apply ℝ ℝ z).continuous.continuousAt.tendsto.comp hφ_lim
    have h2 : Filter.Tendsto (fun n => (1 / (((φ n : ℕ) : ℝ) + 1)) * f (φ n) d) Filter.atTop (𝓝 0) := by
      have hd_lim : Filter.Tendsto (fun n => f (φ n) d) Filter.atTop (𝓝 (fstar d)) :=
        (ContinuousLinearMap.apply ℝ ℝ d).continuous.continuousAt.tendsto.comp hφ_lim
      have hε : Filter.Tendsto (fun n => (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using hε.mul hd_lim
    have hrhs : Filter.Tendsto (fun n => f (φ n) (z + (1 / (((φ n : ℕ) : ℝ) + 1)) • d)) Filter.atTop (𝓝 (fstar z)) := by
      have heq : (fun n => f (φ n) (z + (1 / (((φ n : ℕ) : ℝ) + 1)) • d)) =
          fun n => f (φ n) z + (1 / (((φ n : ℕ) : ℝ) + 1)) * f (φ n) d := by
        funext n; rw [map_add, map_smul, smul_eq_mul]
      rw [heq]; simpa using h1.add h2
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => hfle (φ n) s hs_ch)
  --Wait: could fstar be proportional to L₁? If fstar = α • L₁, then fstar d = α * L₁ d = 0,
  -- Wait: if fstar d = 0, could fstar be proportional to L₁? YES, if we didn't constrain f n!
  -- To guarantee fstar is NEVER proportional to L₁, restrict f n to ker L₁ (or project out L₁)!
  -- Actually, if we replace f n by a functional in a complement of ℝ·L₁? No: any functional on E
  -- that separates convexHull S from z + ε d ALREADY satisfies (f n - α L₁)(u) = f n(u) - α c₁ on S ∪ {z + ε d}
  -- because L₁(z + ε d) = L₁ z + ε L₁ d = c₁!!
  -- YES!! Subtracting ANY multiple of L₁ from f n preserves the separation AND we can choose the unique α
  -- making f n orthogonal to L₁ (in an inner product, or zero on some fixed e₁ with L₁ e₁ = 1)!
  -- Let's pick e₁ with L₁ e₁ = 1 (or if L₁ = 0 we don't care!) and replace f by f - (f e₁) • L₁!
  by_cases hL₁0 : L₁ = 0
  · refine ⟨fstar.toLinearMap, fstar z, hfstar_le, rfl, fun α h => ?_⟩
    rw [hL₁0, smul_zero] at h
    have hf0 : fstar = 0 := ContinuousLinearMap.ext fun x => congr_arg (fun g : E →ₗ[ℝ] ℝ => g x) h
    rw [Metric.mem_sphere, dist_zero_right, hf0, norm_zero] at hfstar_mem
    norm_num at hfstar_mem
  · obtain ⟨e₁, he₁⟩ : ∃ e₁ : E, L₁ e₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hL₁0 (LinearMap.ext fun x => hall x)
    -- Re-run separation and project out L₁ so g n e₁ = 0!
    have hL₁_z : L₁ z = c₁ := by
      rw [convexHull_eq_union] at hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨t, hts, -, hzt⟩ := hz
      rw [Finset.convexHull_eq] at hzt
      obtain ⟨w, -, hw1, hcomb⟩ := hzt
      rw [← hcomb]
      simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul, id]
      have : ∑ u ∈ t, w u * L₁ u = ∑ u ∈ t, w u * c₁ :=
        Finset.sum_congr rfl fun u hu => by rw [hL₁ u (hts hu)]
      rw [this, ← Finset.sum_mul, hw1, one_mul]
    have hsep' : ∀ n : ℕ, ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ g e₁ = 0 ∧
        (∀ u ∈ convexHull ℝ S, g u ≤ g (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d)) := fun n => by
      obtain ⟨f₀, u, hfu, hlt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed
        (hnot (1 / ((n : ℝ) + 1)) (by positivity))
      let L₁c : StrongDual ℝ E := L₁.toContinuousLinearMap
      let f₁ : StrongDual ℝ E := f₀ - (f₀ e₁ / L₁ e₁) • L₁c
      have hf₁_e₁ : f₁ e₁ = 0 := by
        show f₀ e₁ - (f₀ e₁ / L₁ e₁) * L₁ e₁ = 0
        field_simp [he₁]; ring
      have hf₁_diff : ∀ x, L₁ x = c₁ → f₁ x = f₀ x - (f₀ e₁ / L₁ e₁) * c₁ := fun x hx => by
        show f₀ x - (f₀ e₁ / L₁ e₁) * L₁ x = f₀ x - (f₀ e₁ / L₁ e₁) * c₁
        rw [hx]
      have hL₁_pt : L₁ (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d) = c₁ := by
        rw [map_add, map_smul, smul_eq_mul, hL₁_z, hd0, mul_zero, add_zero]
      have hf₁_ne : f₁ ≠ 0 := by
        intro h0
        have h1 : f₁ z = 0 := by rw [h0]; rfl
        have h2 : f₁ (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d) = 0 := by rw [h0]; rfl
        rw [hf₁_diff z hL₁_z] at h1
        rw [hf₁_diff _ hL₁_pt] at h2
        linarith [hfu z hz]
      have hnorm_pos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁_ne
      refine ⟨(‖f₁‖⁻¹) • f₁, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'],
        by show ‖f₁‖⁻¹ * f₁ e₁ = 0; rw [hf₁_e₁, mul_zero], fun x hx => ?_⟩
      have hL₁_x : L₁ x = c₁ := by
        rw [convexHull_eq_union] at hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        obtain ⟨t, hts, -, hxt⟩ := hx
        rw [Finset.convexHull_eq] at hxt
        obtain ⟨w, -, hw1, hcomb⟩ := hxt
        rw [← hcomb]
        simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul, id]
        have : ∑ v ∈ t, w v * L₁ v = ∑ v ∈ t, w v * c₁ :=
          Finset.sum_congr rfl fun v hv => by rw [hL₁ v (hts hv)]
        rw [this, ← Finset.sum_mul, hw1, one_mul]
      show ‖f₁‖⁻¹ * f₁ x ≤ ‖f₁‖⁻¹ * f₁ (z + ((1 : ℝ) / ((n : ℝ) + 1)) • d)
      rw [hf₁_diff x hL₁_x, hf₁_diff _ hL₁_pt]
      exact mul_le_mul_of_nonneg_left (by linarith [hfu x hx]) (inv_nonneg.mpr hnorm_pos.le)
    choose g hgnorm hge₁ hgle using hsep'
    obtain ⟨gstar, hgstar_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hsphere_comp.tendsto_subseq (fun n => by rw [Metric.mem_sphere, dist_zero_right]; exact hgnorm n)
    have hgstar_e₁ : gstar e₁ = 0 := by
      have hl : Filter.Tendsto (fun n => g (ψ n) e₁) Filter.atTop (𝓝 (gstar e₁)) :=
        (ContinuousLinearMap.apply ℝ ℝ e₁).continuous.continuousAt.tendsto.comp hψ_lim
      have h0 : (fun n => g (ψ n) e₁) = fun _ => (0 : ℝ) := funext fun n => hge₁ (ψ n)
      rw [h0] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
    have hgstar_le : ∀ s ∈ S, gstar s ≤ gstar z := fun s hs => by
      have hs_ch : s ∈ convexHull ℝ S := subset_convexHull ℝ S hs
      have hlhs : Filter.Tendsto (fun n => g (ψ n) s) Filter.atTop (𝓝 (gstar s)) :=
        (ContinuousLinearMap.apply ℝ ℝ s).continuous.continuousAt.tendsto.comp hψ_lim
      have h1 : Filter.Tendsto (fun n => g (ψ n) z) Filter.atTop (𝓝 (gstar z)) :=
        (ContinuousLinearMap.apply ℝ ℝ z).continuous.continuousAt.tendsto.comp hψ_lim
      have h2 : Filter.Tendsto (fun n => (1 / (((ψ n : ℕ) : ℝ) + 1)) * g (ψ n) d) Filter.atTop (𝓝 0) := by
        have hd_lim : Filter.Tendsto (fun n => g (ψ n) d) Filter.atTop (𝓝 (gstar d)) :=
          (ContinuousLinearMap.apply ℝ ℝ d).continuous.continuousAt.tendsto.comp hψ_lim
        have hε : Filter.Tendsto (fun n => (1 : ℝ) / (((ψ n : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
        simpa using hε.mul hd_lim
      have hrhs : Filter.Tendsto (fun n => g (ψ n) (z + (1 / (((ψ n : ℕ) : ℝ) + 1)) • d)) Filter.atTop (𝓝 (gstar z)) := by
        have heq : (fun n => g (ψ n) (z + (1 / (((ψ n : ℕ) : ℝ) + 1)) • d)) =
            fun n => g (ψ n) z + (1 / (((ψ n : ℕ) : ℝ) + 1)) * g (ψ n) d := by
          funext n; rw [map_add, map_smul, smul_eq_mul]
        rw [heq]; simpa using h1.add h2
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => hgle (ψ n) s hs_ch)
    refine ⟨gstar.toLinearMap, gstar z, hgstar_le, rfl, fun α h => ?_⟩
    have hval : gstar e₁ = α * L₁ e₁ := congr_arg (fun l : E →ₗ[ℝ] ℝ => l e₁) h
    rw [hgstar_e₁] at hval
    have hα0 : α = 0 := (mul_eq_zero.mp hval.symm).resolve_right he₁
    rw [hα0, zero_smul] at h
    have hg0 : gstar = 0 := ContinuousLinearMap.ext fun x => congr_arg (fun l : E →ₗ[ℝ] ℝ => l x) h
    rw [Metric.mem_sphere, dist_zero_right, hg0, norm_zero] at hgstar_mem
    norm_num at hgstar_mem

/-- Supporting hyperplane on any finite-dimensional real TVS, avoiding `Prod.normedAddCommGroup`
definitional-equality overhead when `E` is a product/function space. -/
lemma exists_supporting_functional_tvs {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E]
    {S : Set E} {z d : E} (hK_comp : IsCompact (convexHull ℝ S))
    (hz : z ∈ convexHull ℝ S)
    (L₁ : E →ₗ[ℝ] ℝ) (c₁ : ℝ) (hL₁ : ∀ s ∈ S, L₁ s = c₁)
    (hd0 : L₁ d = 0)
    (hnot : ∀ ε : ℝ, 0 < ε → z + ε • d ∉ convexHull ℝ S) :
    ∃ (L₂ : E →ₗ[ℝ] ℝ) (c₂ : ℝ),
      (∀ s ∈ S, L₂ s ≤ c₂) ∧ L₂ z = c₂ ∧ (∀ α : ℝ, L₂ ≠ α • L₁) := by
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have himg : convexHull ℝ (e '' S) = e '' convexHull ℝ S :=
    (e.toLinearMap.image_convexHull S).symm
  have hK_comp' : IsCompact (convexHull ℝ (e '' S)) := by
    rw [himg]; exact hK_comp.image he_cont
  have hz' : e z ∈ convexHull ℝ (e '' S) := by
    rw [himg]; exact ⟨z, hz, rfl⟩
  let L₁' : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] ℝ := L₁.comp e.symm.toLinearMap
  have hL₁' : ∀ s ∈ e '' S, L₁' s = c₁ := by
    rintro _ ⟨s, hs, rfl⟩; simp [L₁', hL₁ s hs]
  have hd0' : L₁' (e d) = 0 := by simp [L₁', hd0]
  have hnot' : ∀ ε : ℝ, 0 < ε → e z + ε • e d ∉ convexHull ℝ (e '' S) := fun ε hε hmem => by
    rw [himg] at hmem
    obtain ⟨u, hu, heu⟩ := hmem
    have hu_eq : u = z + ε • d := e.injective (by rw [heu, map_add, map_smul])
    exact hnot ε hε (hu_eq ▸ hu)
  obtain ⟨L₂', c₂, hL₂', hz₂', hindep'⟩ :=
    exists_supporting_functional hK_comp' hz' L₁' c₁ hL₁' hd0' hnot'
  refine ⟨L₂'.comp e.toLinearMap, c₂, fun s hs => hL₂' (e s) ⟨s, hs, rfl⟩, hz₂', fun α h => ?_⟩
  apply hindep' α
  refine LinearMap.ext fun y => ?_
  have hy := congr_arg (fun l : E →ₗ[ℝ] ℝ => l (e.symm y)) h
  simpa [L₁'] using hy

/-! ### Carathéodory cardinality bounds `|V| ≤ |X|` and `|W| ≤ |X| + 1` -/

/-- Direct Carathéodory attainment for `concaveEnv f p` with at most `|X|` support points. -/
theorem caratheodory_concaveEnv_card {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} {fvec : (X → ℝ) → ℝ}
    (hf : Continuous fvec) (heq : ∀ p, f p = fvec (toVec p)) (p : ProbDist X) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
      r ≤ Fintype.card X ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      concaveEnv f p = ∑ j, w j * f (q j) := by
  classical
  have hbdd := (bddAbove_of_continuous_on_simplex hf heq).1
  suffices ∀ y0 : ℝ, y0 = concaveEnv f p →
      ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        r ≤ Fintype.card X ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
        y0 = ∑ j, w j * f (q j) from this _ rfl
  intro y0 hy0
  have hz : (toVec p, y0) ∈ convexHull ℝ (graphOnSimplex fvec) := by
    rw [hy0]; exact concaveEnv_attained hf heq p
  let L₁ : ((X → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ x : X, u.1 x
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c u => by simp only [smul_eq_mul, Finset.mul_sum]; rfl }
  have hL₁ : ∀ s ∈ graphOnSimplex fvec, L₁ s = 1 := by
    rintro _ ⟨v, hv, rfl⟩; exact hv.2
  have hL₁_ne : L₁ ≠ 0 := by
    intro h0
    have h := congr_arg (fun l : ((X → ℝ) × ℝ) →ₗ[ℝ] ℝ => l (toVec p, 0)) h0
    change ∑ x : X, p.pmf x = 0 at h
    rw [p.sum_one] at h; norm_num at h
  have hd0 : L₁ (0, 1) = 0 := by
    change ∑ _x : X, (0 : ℝ) = 0; simp only [Finset.sum_const_zero]
  have hnot : ∀ ε : ℝ, 0 < ε → (toVec p, y0) + ε • ((0 : X → ℝ), (1 : ℝ)) ∉
      convexHull ℝ (graphOnSimplex fvec) := fun ε hε hmem => by
    have hmem' : (toVec p, y0 + ε) ∈ convexHull ℝ (graphOnSimplex fvec) := by
      have hEq : (toVec p, y0 + ε) = (toVec p, y0) + ε • ((0 : X → ℝ), (1 : ℝ)) := by
        refine Prod.ext (funext fun x => by simp) (by simp)
      rwa [hEq]
    obtain ⟨r, w, q, hw0, hw1, hmean, hval⟩ := (mem_convexHull_graph_iff heq p _).1 hmem'
    have hle := convexComb_le_concaveEnv hbdd p w q hw0 hw1 hmean
    linarith
  obtain ⟨L₂, c₂, hL₂, hz₂, hindep⟩ := exists_supporting_functional_tvs
    (isCompact_convexHull_graph hf) hz L₁ 1 hL₁ hd0 hnot
  obtain ⟨t, hts, htcard, hzt⟩ := caratheodory_two_hyperplanes hz L₁ L₂ 1 c₂ hL₁ hL₂ hz₂ hL₁_ne hindep
  have hfr : Module.finrank ℝ ((X → ℝ) × ℝ) = Fintype.card X + 1 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
  rw [Finset.convexHull_eq] at hzt
  obtain ⟨w, hw0, hw1, hcomb⟩ := hzt
  let e := t.equivFin
  have hq_mem : ∀ j : Fin t.card, ∃ q : ProbDist X, (e.symm j).1 = (toVec q, fvec (toVec q)) := fun j => by
    obtain ⟨v, hv, hzv⟩ := hts (e.symm j).2
    exact ⟨ofSimplex hv, by rw [← hzv, toVec_ofSimplex]⟩
  choose q hq using hq_mem
  refine ⟨t.card, fun j => w (e.symm j).1, q, by omega, fun j => hw0 _ (e.symm j).2, ?_, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  · intro x
    have h1 := congr_fun (congr_arg Prod.fst hcomb) x
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
      Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
    change ∑ j, w (e.symm j).1 * (q j).pmf x = toVec p x
    rw [← h1]
    refine Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_
    rw [hq j]; rfl
  · have h2 := congr_arg Prod.snd hcomb
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, id] at h2
    rw [← h2]
    refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_).symm
    dsimp only; rw [hq j, heq (q j)]

/-! ### Finite-dimensional Hahn–Banach Minimax in `ℝ × ℝ` (`mTilde = mStar`) -/

open Classical in
/-- Lifted 2-objective graph `S_W := { (toVec q, G_K(q), G_K(q) - f₁₂(q)) | q ∈ simplex X }`. -/
noncomputable def pairGraph {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Set ((X → ℝ) × (ℝ × ℝ)) :=
  (fun v => if h : v ∈ simplex X then
    (v, (GKFunc W (ofSimplex h), GKFunc W (ofSimplex h) - f12Func W (ofSimplex h)))
    else (v, (0, 0))) '' simplex X

/-- The compact convex slice `K_p := { (y₁, y₂) ∈ ℝ² | (toVec p, (y₁, y₂)) ∈ convexHull ℝ (pairGraph W) }`. -/
def pairSlice {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : Set (ℝ × ℝ) :=
  { y | (toVec p, y) ∈ convexHull ℝ (pairGraph W) }

/-- Primal corner value `m̃(p) := sup_{(y₁, y₂) ∈ K_p} min(y₁, y₂ + f₁₂(p))`. -/
noncomputable def mTilde {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  sSup { v : ℝ | ∃ y ∈ pairSlice W p, v = min y.1 (y.2 + f12Func W p) }

open Classical in
lemma isCompact_convexHull_pairGraph {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    IsCompact (convexHull ℝ (pairGraph W)) := by
  have hcont_GK : ContinuousOn (fun v : X → ℝ => if h : v ∈ simplex X then GKFunc W (ofSimplex h) else 0) (simplex X) := by
    have h1 := continuousOn_concaveEnv (f := fun q => -f2KFunc W q) (fvec := fun v => -f2KVec W v)
      (continuous_f2KVec W).neg (fun q => by rw [f2KVec_toVec])
    have h2 : ContinuousOn (f2KVec W) (simplex X) := (continuous_f2KVec W).continuousOn
    refine (h2.add h1).congr fun v hv => ?_
    simp only [Pi.add_apply, hv, ↓reduceDIte, GKFunc, convexEnv]; rw [← f2KVec_toVec, toVec_ofSimplex]; ring
  let g1 : (X → ℝ) → ℝ := fun v => if h : v ∈ simplex X then GKFunc W (ofSimplex h) else 0
  let g2 : (X → ℝ) → ℝ := fun v => if h : v ∈ simplex X then GKFunc W (ofSimplex h) - f12Func W (ofSimplex h) else 0
  have hg1_cont : ContinuousOn g1 (simplex X) := hcont_GK
  have hg2_cont : ContinuousOn g2 (simplex X) := by
    refine (hcont_GK.sub (continuous_f12Vec W).continuousOn).congr fun v hv => ?_
    simp only [g2, Pi.sub_apply, hv, ↓reduceDIte]; rw [← f12Vec_toVec, toVec_ofSimplex]
  let d : ℕ := Fintype.card X + 3
  let K : Set ((Fin d → ℝ) × (Fin d → X → ℝ)) :=
    simplex (Fin d) ×ˢ Set.univ.pi (fun _ => simplex X)
  have hK : IsCompact K :=
    (isCompact_simplex (Fin d)).prod (isCompact_univ_pi fun _ => isCompact_simplex X)
  let Φ : (Fin d → ℝ) × (Fin d → X → ℝ) → (X → ℝ) × (ℝ × ℝ) := fun wq =>
    (fun x => ∑ j : Fin d, wq.1 j * wq.2 j x,
     (∑ j : Fin d, wq.1 j * g1 (wq.2 j), ∑ j : Fin d, wq.1 j * g2 (wq.2 j)))
  have hΦ_cont : ContinuousOn Φ K := by
    refine ContinuousOn.prodMk (continuous_pi fun x => by fun_prop).continuousOn (ContinuousOn.prodMk ?_ ?_)
    · have ht : ∀ j : Fin d, ContinuousOn (fun wq : (Fin d → ℝ) × (Fin d → X → ℝ) => wq.1 j * g1 (wq.2 j)) K := fun j =>
        (((continuous_apply j).comp continuous_fst).continuousOn).mul
          (hg1_cont.comp ((continuous_apply j).comp continuous_snd).continuousOn (fun wq hwq => hwq.2 j (Set.mem_univ j)))
      fun_prop
    · have ht : ∀ j : Fin d, ContinuousOn (fun wq : (Fin d → ℝ) × (Fin d → X → ℝ) => wq.1 j * g2 (wq.2 j)) K := fun j =>
        (((continuous_apply j).comp continuous_fst).continuousOn).mul
          (hg2_cont.comp ((continuous_apply j).comp continuous_snd).continuousOn (fun wq hwq => hwq.2 j (Set.mem_univ j)))
      fun_prop
  have himg : Φ '' K = convexHull ℝ (pairGraph W) := by
    ext ⟨v, y1, y2⟩
    constructor
    · rintro ⟨⟨w, q⟩, ⟨hw, hq⟩, hEq⟩
      have hmem : Finset.univ.centerMass w (fun j : Fin d => (q j, (g1 (q j), g2 (q j)))) ∈
          convexHull ℝ (pairGraph W) :=
        Finset.univ.centerMass_mem_convexHull (fun j _ => hw.1 j) (by linarith [hw.2])
          (fun j _ => ⟨q j, hq j (Set.mem_univ j), by simp [g1, g2, hq j (Set.mem_univ j)]⟩)
      convert hmem using 1
      rw [← hEq]
      simp only [Φ, Finset.centerMass, hw.2, inv_one, one_smul]
      refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum, Finset.sum_apply, smul_eq_mul]
      · simp [Prod.snd_sum, Prod.fst_sum, smul_eq_mul]
      · simp [Prod.snd_sum, smul_eq_mul]
    · intro hmem
      rw [convexHull_eq_union] at hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨t, hts, hind, hxt⟩ := hmem
      have hcard : t.card ≤ d := by
        have h1 := hind.card_le_finrank_succ
        have hle_fr : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → (X → ℝ) × (ℝ × ℝ)))) ≤
            Module.finrank ℝ ((X → ℝ) × (ℝ × ℝ)) := Submodule.finrank_le _
        have hfr : Module.finrank ℝ ((X → ℝ) × (ℝ × ℝ)) = Fintype.card X + 2 := by
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
        rw [Fintype.card_coe] at h1
        omega
      rw [Finset.convexHull_eq] at hxt
      obtain ⟨w, hw0, hw1, hcomb⟩ := hxt
      let e := t.equivFin
      have hq_mem : ∀ j : Fin t.card, ∃ q : X → ℝ, q ∈ simplex X ∧ (e.symm j).1 = (q, (g1 q, g2 q)) := fun j => by
        obtain ⟨q, hq, hzq⟩ := hts (e.symm j).2
        exact ⟨q, hq, by rw [← hzq]; simp [g1, g2, hq]⟩
      choose q hq_s hq_eq using hq_mem
      obtain ⟨x₀⟩ := ‹Nonempty X›
      let p₀ : X → ℝ := fun x => if x = x₀ then 1 else 0
      have hp₀ : p₀ ∈ simplex X := ⟨fun x => by dsimp [p₀]; split_ifs <;> norm_num, by simp [p₀]⟩
      let w' : Fin d → ℝ := fun j => if h : j.1 < t.card then w (e.symm ⟨j.1, h⟩).1 else 0
      let q' : Fin d → X → ℝ := fun j => if h : j.1 < t.card then q ⟨j.1, h⟩ else p₀
      have hsum_cast : ∀ (g : Fin d → ℝ), (∀ j : Fin d, ¬ j.1 < t.card → g j = 0) →
          ∑ j : Fin d, g j = ∑ i : Fin t.card, g (Fin.castLE hcard i) := fun g hg => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hcard)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hcard h)]
        · intro j _ hj; apply hg j; intro hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hw'_s : w' ∈ simplex (Fin d) := by
        refine ⟨fun j => by dsimp only [w']; split_ifs with h; exact hw0 _ (e.symm ⟨j.1, h⟩).2; exact le_rfl, ?_⟩
        rw [hsum_cast w' (fun j hj => by simp [w', hj]), ← hw1]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2) (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp [w', Fin.castLE, i.2])
      have hq'_s : q' ∈ Set.univ.pi (fun _ : Fin d => simplex X) := fun j _ => by
        dsimp only [q']; split_ifs with h; exact hq_s ⟨j.1, h⟩; exact hp₀
      refine ⟨(w', q'), ⟨hw'_s, hq'_s⟩, Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)⟩
      · have h1 := congr_fun (congr_arg Prod.fst hcomb) x
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
          Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
        dsimp only [Φ]
        rw [hsum_cast (fun j => w' j * q' j x) (fun j hj => by simp [w', hj]), ← h1]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2) (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
      · have h2 := congr_arg (fun u => u.2.1) hcomb
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum, Prod.fst_sum,
          Prod.smul_snd, Prod.smul_fst, smul_eq_mul, id] at h2
        dsimp only [Φ]
        rw [hsum_cast (fun j => w' j * g1 (q' j)) (fun j hj => by simp [w', hj]), ← h2]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2) (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
      · have h3 := congr_arg (fun u => u.2.2) hcomb
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum,
          Prod.smul_snd, smul_eq_mul, id] at h3
        dsimp only [Φ]
        rw [hsum_cast (fun j => w' j * g2 (q' j)) (fun j hj => by simp [w', hj]), ← h3]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2) (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
  rw [← himg]
  exact hK.image_of_continuousOn hΦ_cont

lemma mem_pairSlice_iff {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) (y : ℝ × ℝ) :
    y ∈ pairSlice W p ↔
      ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
        y.1 = ∑ j, w j * GKFunc W (q j) ∧
        y.2 = ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)) := by
  classical
  constructor
  · intro hmem
    unfold pairSlice at hmem
    rw [convexHull_eq_union] at hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, hts, -, hxt⟩ := hmem
    rw [Finset.convexHull_eq] at hxt
    obtain ⟨w, hw0, hw1, hcomb⟩ := hxt
    let e := t.equivFin
    have hq_mem : ∀ j : Fin t.card, ∃ q : ProbDist X,
        (e.symm j).1 = (toVec q, (GKFunc W q, GKFunc W q - f12Func W q)) := fun j => by
      obtain ⟨v, hv, hzv⟩ := hts (e.symm j).2
      simp only [hv, ↓reduceDIte] at hzv
      exact ⟨ofSimplex hv, by rw [← hzv, toVec_ofSimplex]⟩
    choose q hq using hq_mem
    refine ⟨t.card, fun j => w (e.symm j).1, q, fun j => hw0 _ (e.symm j).2, ?_, ?_, ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
        (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    · intro x
      have h1 := congr_fun (congr_arg Prod.fst hcomb) x
      simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
        Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
      change ∑ j, w (e.symm j).1 * (q j).pmf x = toVec p x
      rw [← h1]
      refine Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
        (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_
      rw [hq j]; rfl
    · have h2 := congr_arg (fun u => u.2.1) hcomb
      simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum, Prod.fst_sum,
        Prod.smul_snd, Prod.smul_fst, smul_eq_mul, id] at h2
      rw [← h2]
      refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
        (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_).symm
      dsimp only; rw [hq j]
    · have h3 := congr_arg (fun u => u.2.2) hcomb
      simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum,
        Prod.smul_snd, smul_eq_mul, id] at h3
      rw [← h3]
      refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
        (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_).symm
      dsimp only; rw [hq j]
  · rintro ⟨r, w, q, hw0, hw1, hmean, hy1, hy2⟩
    unfold pairSlice
    have hmem : Finset.univ.centerMass w
        (fun j : Fin r => (toVec (q j), (GKFunc W (q j), GKFunc W (q j) - f12Func W (q j)))) ∈
        convexHull ℝ (pairGraph W) :=
      Finset.univ.centerMass_mem_convexHull (fun j _ => hw0 j) (by linarith [hw1]) (fun j _ =>
        ⟨toVec (q j), toVec_mem_simplex (q j), by simp only [toVec_mem_simplex, ↓reduceDIte, ofSimplex_toVec]⟩)
    have hEq : (toVec p, y) = Finset.univ.centerMass w
        (fun j : Fin r => (toVec (q j), (GKFunc W (q j), GKFunc W (q j) - f12Func W (q j)))) := by
      simp only [Finset.centerMass, hw1, inv_one, one_smul]
      refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (hmean x).symm
      · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        exact hy1
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
        exact hy2
    show (toVec p, y) ∈ convexHull ℝ (pairGraph W)
    rwa [hEq]

set_option maxHeartbeats 600000 in
/-- **Minimax Identity (`m̃(p) = m*(p)`)** via finite-dimensional Hahn–Banach separation in `ℝ × ℝ`,
together with Carathéodory attainment `|W| ≤ |X| + 1`. -/
theorem mTilde_eq_mStar_and_card {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    mTilde W p = mStar W p ∧
    ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
      r ≤ Fintype.card X + 1 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      mStar W p ≤ ∑ j, w j * GKFunc W (q j) ∧
      mStar W p ≤ f12Func W p + ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)) := by
  classical
  have hcomp_ch := isCompact_convexHull_pairGraph W
  have hK_comp : IsCompact (pairSlice W p) := by
    have hcl : IsClosed (pairSlice W p) :=
      hcomp_ch.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : pairSlice W p ⊆ Prod.snd '' convexHull ℝ (pairGraph W) := fun y hy => ⟨(toVec p, y), hy, rfl⟩
    exact IsCompact.of_isClosed_subset (hcomp_ch.image continuous_snd) hcl hsub
  have hK_conv : Convex ℝ (pairSlice W p) := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    have h := (convex_convexHull ℝ (pairGraph W)) hy1 hy2 ha hb hab
    have hEq : (toVec p, a • y1 + b • y2) = a • (toVec p, y1) + b • (toVec p, y2) := by
      refine Prod.ext (funext fun x => ?_) rfl
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, hab, one_mul]
    show (toVec p, a • y1 + b • y2) ∈ convexHull ℝ (pairGraph W)
    rwa [hEq]
  have hK_ne : (pairSlice W p).Nonempty := by
    refine ⟨(GKFunc W p, GKFunc W p - f12Func W p), (mem_pairSlice_iff W p _).2 ?_⟩
    exact ⟨1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp, by simp⟩
  -- Attain maximum of (y₁, y₂) ↦ min y₁ (y₂ + f₁₂(p)) on compact pairSlice W p
  have hcont_obj : Continuous (fun y : ℝ × ℝ => min y.1 (y.2 + f12Func W p)) :=
    continuous_fst.min (continuous_snd.add continuous_const)
  obtain ⟨ystar, hystar_mem, hystar_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_obj.continuousOn
  have hmTilde_eq : mTilde W p = min ystar.1 (ystar.2 + f12Func W p) := by
    apply le_antisymm
    · refine csSup_le ⟨min ystar.1 (ystar.2 + f12Func W p), ystar, hystar_mem, rfl⟩ ?_
      rintro v ⟨y, hy, rfl⟩; exact hystar_max hy
    · refine le_csSup ⟨min ystar.1 (ystar.2 + f12Func W p), ?_⟩ ⟨ystar, hystar_mem, rfl⟩
      rintro v ⟨y, hy, rfl⟩; exact hystar_max hy
  -- Weak duality: mTilde W p ≤ mStar W p
  have hweak : mTilde W p ≤ mStar W p := by
    rw [hmTilde_eq]
    unfold mStar
    refine le_csInf ⟨psiCurve W p 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro v ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
    obtain ⟨r, w, q, hw0, hw1, hmean, hy1, hy2⟩ := (mem_pairSlice_iff W p ystar).1 hystar_mem
    have hbdd_g := (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
    have hbdd_f12 := bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)
    have hbdd_lam : BddAbove (Set.range fun u => GKFunc W u - lam * f12Func W u) := by
      obtain ⟨M1, hM1⟩ := hbdd_g
      obtain ⟨m2, hm2⟩ := hbdd_f12.2
      exact ⟨M1 - lam * m2, by
        rintro _ ⟨u, rfl⟩
        have h1 := (GKFunc_le_gFunc W u).trans (hM1 ⟨u, rfl⟩)
        have h2 : lam * m2 ≤ lam * f12Func W u := mul_le_mul_of_nonneg_left (hm2 ⟨u, rfl⟩) hlam0
        linarith⟩
    have hcomb := convexComb_le_concaveEnv hbdd_lam p w q hw0 hw1 hmean
    have hlin : (1 - lam) * ystar.1 + lam * (ystar.2 + f12Func W p) =
        lam * f12Func W p + ∑ j, w j * (GKFunc W (q j) - lam * f12Func W (q j)) := by
      rw [hy1, hy2]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h2 : lam * ∑ j, w j * f12Func W (q j) = ∑ j, w j * (lam * f12Func W (q j)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hmin_le : min ystar.1 (ystar.2 + f12Func W p) ≤ (1 - lam) * ystar.1 + lam * (ystar.2 + f12Func W p) := by
      have h1 : (1 - lam) * min ystar.1 (ystar.2 + f12Func W p) ≤ (1 - lam) * ystar.1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : lam * min ystar.1 (ystar.2 + f12Func W p) ≤ lam * (ystar.2 + f12Func W p) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hlam0
      linarith
    unfold psiCurve; linarith
  -- Strong duality: mStar W p ≤ mTilde W p via Hahn-Banach separation in ℝ × ℝ!
  have hstrong : mStar W p ≤ mTilde W p := by
    -- Show ∀ ε > 0, mStar W p ≤ mTilde W p + ε
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let t := mTilde W p
    let Q : Set (ℝ × ℝ) := Set.Ici (t + ε) ×ˢ Set.Ici (t + ε - f12Func W p)
    have hQ_conv : Convex ℝ Q := (convex_Ici _).prod (convex_Ici _)
    have hQ_closed : IsClosed Q := isClosed_Ici.prod isClosed_Ici
    have hdisj : Disjoint (pairSlice W p) Q := by
      rw [Set.disjoint_left]
      intro y hy hQ
      have hle : min y.1 (y.2 + f12Func W p) ≤ t := by
        dsimp only [t]; rw [hmTilde_eq]; exact hystar_max hy
      have hge : t + ε ≤ min y.1 (y.2 + f12Func W p) := le_min hQ.1 (by have h2 : t + ε - f12Func W p ≤ y.2 := hQ.2; linarith)
      linarith
    obtain ⟨L, u, v, hLu, huv, hvL⟩ := geometric_hahn_banach_compact_closed
      hK_conv hK_comp hQ_conv hQ_closed hdisj
    let a := L (1, 0)
    let b := L (0, 1)
    have hL_eval : ∀ y : ℝ × ℝ, L y = a * y.1 + b * y.2 := fun ⟨y1, y2⟩ => by
      have hdecomp : (y1, y2) = y1 • ((1 : ℝ), (0 : ℝ)) + y2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a, b]; ring
    have ha_nn : 0 ≤ a := by
      by_contra ha; push Not at ha
      let M := max 0 ((v - L (t + ε, t + ε - f12Func W p)) / a + 1)
      have hM : 0 ≤ M := le_max_left _ _
      have hmemQ : (t + ε + M, t + ε - f12Func W p) ∈ Q :=
        ⟨show t + ε ≤ t + ε + M by linarith, show t + ε - f12Func W p ≤ t + ε - f12Func W p from le_rfl⟩
      have hgt := hvL _ hmemQ
      have hval : L (t + ε + M, t + ε - f12Func W p) = L (t + ε, t + ε - f12Func W p) + a * M := by
        rw [hL_eval, hL_eval]; ring
      have hleM : (v - L (t + ε, t + ε - f12Func W p)) / a + 1 ≤ M := le_max_right _ _
      have haM : a * M ≤ a * ((v - L (t + ε, t + ε - f12Func W p)) / a + 1) :=
        mul_le_mul_of_nonpos_left hleM ha.le
      rw [mul_add, mul_div_cancel₀ _ ha.ne] at haM
      linarith
    have hb_nn : 0 ≤ b := by
      by_contra hb; push Not at hb
      let M := max 0 ((v - L (t + ε, t + ε - f12Func W p)) / b + 1)
      have hM : 0 ≤ M := le_max_left _ _
      have hmemQ : (t + ε, t + ε - f12Func W p + M) ∈ Q :=
        ⟨show t + ε ≤ t + ε from le_rfl, show t + ε - f12Func W p ≤ t + ε - f12Func W p + M by linarith⟩
      have hgt := hvL _ hmemQ
      have hval : L (t + ε, t + ε - f12Func W p + M) = L (t + ε, t + ε - f12Func W p) + b * M := by
        rw [hL_eval, hL_eval]; ring
      have hleM : (v - L (t + ε, t + ε - f12Func W p)) / b + 1 ≤ M := le_max_right _ _
      have hbM : b * M ≤ b * ((v - L (t + ε, t + ε - f12Func W p)) / b + 1) :=
        mul_le_mul_of_nonpos_left hleM hb.le
      rw [mul_add, mul_div_cancel₀ _ hb.ne] at hbM
      linarith
    have hab_pos : 0 < a + b := by
      by_contra hle; push Not at hle
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have h1 := hLu ystar hystar_mem
      have h2 := hvL (t + ε, t + ε - f12Func W p) ⟨show t + ε ≤ t + ε from le_rfl, show t + ε - f12Func W p ≤ t + ε - f12Func W p from le_rfl⟩
      rw [hL_eval, ha0, hb0] at h1 h2
      linarith
    let lam := b / (a + b)
    have hlam0 : 0 ≤ lam := div_nonneg hb_nn hab_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hab_pos).2 (by linarith)
    have h1lam : 1 - lam = a / (a + b) := by dsimp only [lam]; field_simp [hab_pos.ne']; ring
    -- Show psiCurve W p lam ≤ t + ε
    have hpsi_le : psiCurve W p lam ≤ t + ε := by
      unfold psiCurve
      have hcav_le : concaveEnv (fun q => GKFunc W q - lam * f12Func W q) p ≤ t + ε - lam * f12Func W p := by
        refine csSup_le (concaveEnv_set_nonempty (fun q => GKFunc W q - lam * f12Func W q) p) ?_
        rintro val ⟨r, w, q, hw0, hw1, hmean, rfl⟩
        let y : ℝ × ℝ := (∑ j, w j * GKFunc W (q j), ∑ j, w j * (GKFunc W (q j) - f12Func W (q j)))
        have hy_mem : y ∈ pairSlice W p := (mem_pairSlice_iff W p y).2 ⟨r, w, q, hw0, hw1, hmean, rfl, rfl⟩
        have h1 := hLu y hy_mem
        have h2 := hvL (t + ε, t + ε - f12Func W p) ⟨show t + ε ≤ t + ε from le_rfl, show t + ε - f12Func W p ≤ t + ε - f12Func W p from le_rfl⟩
        rw [hL_eval] at h1 h2
        have hlt_tot : a * y.1 + b * y.2 < a * (t + ε) + b * (t + ε - f12Func W p) := lt_trans h1 (lt_trans huv h2)
        have hdiv := div_lt_div_of_pos_right hlt_tot hab_pos
        have hlhs_eq : (a * y.1 + b * y.2) / (a + b) = ∑ j, w j * (GKFunc W (q j) - lam * f12Func W (q j)) := by
          dsimp only [y, lam]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hmul : ∑ j, w j * (b / (a + b) * f12Func W (q j)) = (b / (a + b)) * ∑ j, w j * f12Func W (q j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hmul]; field_simp [hab_pos.ne']; ring
        have hrhs_eq : (a * (t + ε) + b * (t + ε - f12Func W p)) / (a + b) = t + ε - lam * f12Func W p := by
          dsimp only [lam]; field_simp [hab_pos.ne']; ring
        linarith
      linarith
    have hmStar_le : mStar W p ≤ psiCurve W p lam := by
      unfold mStar
      refine csInf_le ?_ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
      exact ⟨mTilde W p, by
        rintro val ⟨l, ⟨hl0, hl1⟩, rfl⟩
        have h1 := hweak
        unfold mStar at h1
        -- Directly: mTilde W p ≤ psiCurve W p l (same proof as hweak)
        rw [hmTilde_eq]
        obtain ⟨r, w, q, hw0, hw1, hmean, hy1, hy2⟩ := (mem_pairSlice_iff W p ystar).1 hystar_mem
        have hbdd_g := (bddAbove_of_continuous_on_simplex (continuous_gVec W) (fun q => (gVec_toVec W q).symm)).1
        have hbdd_f12 := bddAbove_of_continuous_on_simplex (continuous_f12Vec W) (fun q => (f12Vec_toVec W q).symm)
        have hbdd_l : BddAbove (Set.range fun u => GKFunc W u - l * f12Func W u) := by
          obtain ⟨M1, hM1⟩ := hbdd_g; obtain ⟨m2, hm2⟩ := hbdd_f12.2
          exact ⟨M1 - l * m2, by rintro _ ⟨u, rfl⟩; linarith [(GKFunc_le_gFunc W u).trans (hM1 ⟨u, rfl⟩),
            mul_le_mul_of_nonneg_left (hm2 ⟨u, rfl⟩) hl0]⟩
        have hcomb := convexComb_le_concaveEnv hbdd_l p w q hw0 hw1 hmean
        have hlin : (1 - l) * ystar.1 + l * (ystar.2 + f12Func W p) =
            l * f12Func W p + ∑ j, w j * (GKFunc W (q j) - l * f12Func W (q j)) := by
          rw [hy1, hy2]; simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h2 : l * ∑ j, w j * f12Func W (q j) = ∑ j, w j * (l * f12Func W (q j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hmin_le : min ystar.1 (ystar.2 + f12Func W p) ≤ (1 - l) * ystar.1 + l * (ystar.2 + f12Func W p) := by
          have ha' := mul_le_mul_of_nonneg_left (min_le_left ystar.1 (ystar.2 + f12Func W p)) (show 0 ≤ 1 - l by linarith)
          have hb' := mul_le_mul_of_nonneg_left (min_le_right ystar.1 (ystar.2 + f12Func W p)) hl0
          linarith
        unfold psiCurve; linarith⟩
    exact hmStar_le.trans hpsi_le
  have heq_m : mTilde W p = mStar W p := le_antisymm hweak hstrong
  -- Apply Carathéodory on pairGraph W at z = (toVec p, ystar) with d = (0, (1, 1)) to get |W| ≤ |X| + 1!
  let E := (X → ℝ) × (ℝ × ℝ)
  let z : E := (toVec p, ystar)
  have hz : z ∈ convexHull ℝ (pairGraph W) := hystar_mem
  let L₁ : E →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ x : X, u.1 x
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c u => by simp only [smul_eq_mul, Finset.mul_sum]; rfl }
  have hL₁ : ∀ s ∈ pairGraph W, L₁ s = 1 := by
    rintro _ ⟨v, hv, rfl⟩; simp only [hv, ↓reduceDIte, L₁, LinearMap.coe_mk, AddHom.coe_mk]; exact hv.2
  have hL₁_ne : L₁ ≠ 0 := by
    intro h0; have := congr_arg (fun l : E →ₗ[ℝ] ℝ => l (toVec p, (0, 0))) h0
    simp [L₁, toVec, p.sum_one] at this
  let d : E := (0, (1, 1))
  have hd0 : L₁ d = 0 := by simp [L₁, d]
  have hnot : ∀ ε : ℝ, 0 < ε → z + ε • d ∉ convexHull ℝ (pairGraph W) := fun ε hε hmem => by
    have hmem' : (ystar.1 + ε, ystar.2 + ε) ∈ pairSlice W p := by
      show (toVec p, (ystar.1 + ε, ystar.2 + ε)) ∈ convexHull ℝ (pairGraph W)
      have hEq : (toVec p, (ystar.1 + ε, ystar.2 + ε)) = z + ε • d := by
        dsimp only [z, d, E]
        refine Prod.ext (funext fun x => by simp) (Prod.ext (by simp) (by simp))
      rwa [hEq]
    have hle : min (ystar.1 + ε) (ystar.2 + ε + f12Func W p) ≤ min ystar.1 (ystar.2 + f12Func W p) := hystar_max hmem'
    have hgt : min ystar.1 (ystar.2 + f12Func W p) < min (ystar.1 + ε) (ystar.2 + ε + f12Func W p) := by
      rw [lt_min_iff]; exact ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    linarith
  obtain ⟨L₂, c₂, hL₂, hz₂, hindep⟩ := exists_supporting_functional hcomp_ch hz L₁ 1 hL₁ hd0 hnot
  obtain ⟨t, hts, htcard, hzt⟩ := caratheodory_two_hyperplanes hz L₁ L₂ 1 c₂ hL₁ hL₂ hz₂ hL₁_ne hindep
  have hfr : Module.finrank ℝ E = Fintype.card X + 2 := by
    simp [E, Module.finrank_prod]
  rw [Finset.convexHull_eq] at hzt
  obtain ⟨w, hw0, hw1, hcomb⟩ := hzt
  let e := t.equivFin
  have hq_mem : ∀ j : Fin t.card, ∃ q : ProbDist X,
      (e.symm j).1 = (toVec q, (GKFunc W q, GKFunc W q - f12Func W q)) := fun j => by
    obtain ⟨v, hv, hzv⟩ := hts (e.symm j).2
    simp only [hv, ↓reduceDIte] at hzv
    exact ⟨ofSimplex hv, by rw [← hzv, toVec_ofSimplex]⟩
  choose q hq using hq_mem
  have hcomb' : t.centerMass w (id : (X → ℝ) × (ℝ × ℝ) → (X → ℝ) × (ℝ × ℝ)) = (toVec p, ystar) := hcomb
  have hy1_eq : ystar.1 = ∑ j : Fin t.card, w (e.symm j).1 * GKFunc W (q j) := by
    have h2 := congr_arg (fun u => u.2.1) hcomb'
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum, Prod.fst_sum,
      Prod.smul_snd, Prod.smul_fst, smul_eq_mul, id] at h2
    rw [← h2]
    refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_).symm
    rw [hq j]
  have hy2_eq : ystar.2 = ∑ j : Fin t.card, w (e.symm j).1 * (GKFunc W (q j) - f12Func W (q j)) := by
    have h3 := congr_arg (fun u => u.2.2) hcomb'
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, id] at h3
    rw [← h3]
    refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_).symm
    rw [hq j]
  refine ⟨heq_m, t.card, fun j => w (e.symm j).1, q, by omega, fun j => hw0 _ (e.symm j).2, ?_, ?_, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  · intro x
    have h1 := congr_fun (congr_arg Prod.fst hcomb') x
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
      Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
    change ∑ j, w (e.symm j).1 * (q j).pmf x = toVec p x
    rw [← h1]
    refine Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1) (fun j _ => (e.symm j).2)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_
    rw [hq j]; rfl
  · rw [← hy1_eq, ← heq_m, hmTilde_eq]; exact min_le_left _ _
  · rw [← hy2_eq, ← heq_m, hmTilde_eq]; linarith [min_le_right ystar.1 (ystar.2 + f12Func W p)]

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
