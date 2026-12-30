import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ConvexityAndSync

/-!
# Lemma 3 & Theorem 4: Polytope-Dominance "Miracle" Inequality and MAC-Optimality

This module formalizes:
- **Lemma 3** (`lem:miracle`, 100% from first principles, zero `CitedInputs`):
  1. Polytope identity `C^{(U)} = P^{(U)}` for every `U ⊆ M` under **(A)** and **(B)**.
  2. Polytope-Dominance "Miracle" Inequality `V(q) = max_i L_i(q) = max_{j ∈ S(q)} L_j(q)`.
- **Theorem 4** (`thm:nec-suff`, Complete Asymmetric `N ≥ 2` MAC-Optimality Characterization):
  1. Necessity `(3) → (5)` by strong induction on `|S|` using Lemma 2 (Type I and Type II).
  2. Fluid-limit Lyapunov ODE `V(q(T)) = 0` (proved from first principles via Lemma 3(2)).
  3. Sufficiency `(5) → (4)` via Dai (1995) / Foss–Konstantopoulos (2004) fluid-limit stability.
  4. Full 5-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4) ↔ (5)` plus `C = P^{(M)}` and joint-law
     invariance.
-/

noncomputable section

open scoped BigOperators
open Set Finset Filter Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Lemma 3: Polytope Identity and Miracle Inequality -/

namespace MarginalProfile

variable {N : ℕ} (P : MarginalProfile N)

lemma convex_polytope (U : Finset (Fin N)) : Convex ℝ (P.polytope U) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_, ?_⟩
  · intro j hj
    simp [hx.2.1 j hj, hy.2.1 j hj]
  · intro j hj
    have hL : P.L j (a • x + b • y) = a * P.L j x + b * P.L j y := by
      unfold L
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; congr 1; ext k; ring
      · rw [Finset.mul_sum]; congr 1; ext k; ring
    rw [hL]
    nlinarith [hx.2.2 j hj, hy.2.2 j hj]

lemma isCompact_polytope (U : Finset (Fin N)) : IsCompact (P.polytope U) := by
  let B : Set (Fin N → ℝ) := Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (P.q {j} j))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : P.polytope U ⊆ B := by
    intro x hx j _
    refine ⟨hx.1 j, ?_⟩
    by_cases hj : j ∈ U
    · have h1 : P.aMat j j * x j ≤ P.L j x := by
        unfold L
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (P.aMat_nonneg j k) (hx.1 k)) (Finset.mem_univ j)
      have h2 := le_trans h1 (hx.2.2 j hj)
      rw [P.aMat_diag, one_div_mul_eq_div, div_le_one (P.pos {j} j (Finset.mem_singleton_self j))] at h2
      exact h2
    · rw [hx.2.1 j hj]
      exact le_of_lt (P.pos {j} j (Finset.mem_singleton_self j))
  have hclosed : IsClosed (P.polytope U) := by
    have heq : P.polytope U =
        (⋂ j : Fin N, {x : Fin N → ℝ | 0 ≤ x j}) ∩
        (⋂ j ∈ Finset.univ.filter (fun j => j ∉ U), {x : Fin N → ℝ | x j = 0}) ∩
        (⋂ j ∈ U, {x : Fin N → ℝ | P.L j x ≤ 1}) := by
      ext x; simp only [polytope, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_setOf_eq]; tauto
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_biInter fun j _ => isClosed_eq (continuous_apply j) continuous_const
    · refine isClosed_biInter fun j _ => isClosed_le ?_ continuous_const
      unfold L
      have hcont : ∀ s : Finset (Fin N), Continuous (fun x : Fin N → ℝ => ∑ k ∈ s, P.aMat j k * x k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_apply a)).add ih
      exact hcont Finset.univ
  exact hB.of_isClosed_subset hclosed hsub

lemma isCompact_subCapacityRegion (U : Finset (Fin N)) : IsCompact (P.subCapacityRegion U) := by
  unfold subCapacityRegion
  have hfin : (P.vertex '' {T : Finset (Fin N) | T ⊆ U}).Finite :=
    Set.Finite.image _ (Set.toFinite _)
  exact hfin.isCompact_convexHull (𝕜 := ℝ)

/-- **Lemma 3, Part 1 (`lem:miracle`):**
    Under **(A)** and **(B)**, `C^{(U)} = P^{(U)}` for every `U ⊆ M`. -/
theorem lemma3_polytope_identity (hA : P.CondA) (hB : P.CondB) :
    ∀ U : Finset (Fin N), P.subCapacityRegion U = P.polytope U := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    apply Set.Subset.antisymm
    · -- C^{(U)} ⊆ P^{(U)}
      unfold subCapacityRegion
      apply convexHull_min _ (P.convex_polytope U)
      rintro _ ⟨T, hTU, rfl⟩
      refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases h : j ∈ T
        · exact le_of_lt (P.pos T j h)
        · rw [vertex, P.zero_of_not_mem T j h]
      · exact P.zero_of_not_mem T j (fun h => hj (hTU h))
      · by_cases h : j ∈ T
        · exact le_of_eq (hA T j h)
        · exact hB T j h
    · -- P^{(U)} ⊆ C^{(U)} via Krein–Milman on compact convex P^{(U)}
      have hKM : closure (convexHull ℝ ((P.polytope U).extremePoints ℝ)) = P.polytope U :=
        closure_convexHull_extremePoints (P.isCompact_polytope U) (P.convex_polytope U)
      rw [← hKM]
      apply closure_minimal _ (P.isCompact_subCapacityRegion U).isClosed
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      have hxP : x ∈ P.polytope U := hx.1
      by_cases hzero : ∃ r ∈ U, x r = 0
      · obtain ⟨r, hrU, hxr⟩ := hzero
        have hxErase : x ∈ P.polytope (U.erase r) := by
          refine ⟨hxP.1, ?_, fun j hj => hxP.2.2 j (Finset.mem_of_mem_erase hj)⟩
          intro j hj
          by_cases hjr : j = r
          · subst hjr; exact hxr
          · exact hxP.2.1 j (fun h => hj (Finset.mem_erase.mpr ⟨hjr, h⟩))
        have hcard_lt : (U.erase r).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hrU
        rw [← ih (U.erase r).card hcard_lt (U.erase r) rfl] at hxErase
        exact convexHull_mono (Set.image_mono fun T hT => Finset.Subset.trans hT (Finset.erase_subset r U)) hxErase
      · push_neg at hzero
        have hxpos : ∀ j ∈ U, 0 < x j := fun j hj =>
          lt_of_le_of_ne (hxP.1 j) (Ne.symm (hzero j hj))
        let T_tight := U.filter (fun j => P.L j x = 1)
        -- Linear map M : (U → ℝ) → (T_tight → ℝ), (M v)_j = ∑_{k ∈ U} a_{jk} v_k
        let M : (U → ℝ) →ₗ[ℝ] (T_tight → ℝ) :=
          { toFun := fun v j => ∑ k : U, P.aMat j.1 k.1 * v k
            map_add' := fun v w => by
              ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              congr 1; ext k; ring }
        -- M is injective: any nonzero kernel vector v gives x ± ε v ∈ P^{(U)}, contradicting extremality
        have hMinj : Function.Injective M := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          by_contra hv0
          let vExt : Fin N → ℝ := fun k => if hk : k ∈ U then v ⟨k, hk⟩ else 0
          have hvExt_ne : vExt ≠ 0 := by
            intro h0; apply hv0; ext ⟨k, hk⟩
            have := congr_fun h0 k; simpa [vExt, hk] using this
          have hLv_tight : ∀ j ∈ T_tight, P.L j vExt = 0 := by
            intro j hj
            have h1 := congr_fun hv ⟨j, hj⟩
            dsimp [M] at h1
            unfold L
            rw [← Finset.sum_subset (Finset.subset_univ U)]
            · rw [← Finset.sum_coe_sort U (fun k => P.aMat j k * vExt k)]
              convert h1 using 1
              apply Finset.sum_congr rfl
              intro ⟨k, hk⟩ _
              simp [vExt, hk]
            · intro k _ hk; simp [vExt, hk]
          -- Pick ε > 0 small enough that x ± ε vExt ∈ P^{(U)}
          have hpos_eps : ∃ ε : ℝ, 0 < ε ∧
              (∀ j ∈ U, ε * |vExt j| ≤ x j) ∧
              (∀ j ∈ U, j ∉ T_tight → ε * |P.L j vExt| ≤ 1 - P.L j x) := by
            let B1 : ℝ := U.sup' (by
              by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
              apply hvExt_ne; ext k; simp [vExt, hne]) (fun j => |vExt j| / x j)
            let S_sl := U.filter (fun j => j ∉ T_tight)
            let B2 : ℝ := if hne : S_sl.Nonempty then
                S_sl.sup' hne (fun j => |P.L j vExt| / (1 - P.L j x))
              else 0
            let B := max B1 B2 + 1
            have hB1_nn : 0 ≤ B1 := by
              have ⟨j0, hj0⟩ : U.Nonempty := by
                by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
                apply hvExt_ne; ext k; simp [vExt, hne]
              exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt (hxpos j0 hj0)))
                (Finset.le_sup' (fun j => |vExt j| / x j) hj0)
            have hBpos : 0 < B := by
              have : 0 ≤ max B1 B2 := le_trans hB1_nn (le_max_left _ _)
              linarith
            refine ⟨1 / B, one_div_pos.mpr hBpos, ?_, ?_⟩
            · intro j hj
              have hle : |vExt j| / x j ≤ B1 := Finset.le_sup' (fun j => |vExt j| / x j) hj
              have hleB : |vExt j| / x j ≤ B := le_trans hle (le_trans (le_max_left _ _) (by linarith))
              rw [one_div_mul_eq_div, div_le_iff₀ hBpos]
              have := (div_le_iff₀ (hxpos j hj)).mp hleB
              linarith
            · intro j hj hjT
              have hjS : j ∈ S_sl := Finset.mem_filter.mpr ⟨hj, hjT⟩
              have hne : S_sl.Nonempty := ⟨j, hjS⟩
              have hlt : P.L j x < 1 := lt_of_le_of_ne (hxP.2.2 j hj)
                (fun heq => hjT (Finset.mem_filter.mpr ⟨hj, heq⟩))
              have h1m : 0 < 1 - P.L j x := sub_pos.mpr hlt
              have hle : |P.L j vExt| / (1 - P.L j x) ≤ B2 := by
                dsimp [B2]; rw [dif_pos hne]
                exact Finset.le_sup' (fun j => |P.L j vExt| / (1 - P.L j x)) hjS
              have hleB : |P.L j vExt| / (1 - P.L j x) ≤ B :=
                le_trans hle (le_trans (le_max_right _ _) (by linarith))
              rw [one_div_mul_eq_div, div_le_iff₀ hBpos]
              have := (div_le_iff₀ h1m).mp hleB
              linarith
          obtain ⟨ε, hε, hε1, hε2⟩ := hpos_eps
          have hmem_pm : ∀ s : ℝ, |s| = 1 → x + (s * ε) • vExt ∈ P.polytope U := by
            intro s hs
            refine ⟨?_, ?_, ?_⟩
            · intro j
              by_cases hj : j ∈ U
              · have h1 : |s * ε * vExt j| ≤ x j := by
                  rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]
                  exact hε1 j hj
                have := (abs_le.mp h1).1
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linarith
              · simp [vExt, hj, hxP.2.1 j hj]
            · intro j hj; simp [vExt, hj, hxP.2.1 j hj]
            · intro j hj
              have hL : P.L j (x + (s * ε) • vExt) = P.L j x + s * ε * P.L j vExt := by
                unfold L; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                  Finset.sum_add_distrib]
                congr 1; rw [Finset.mul_sum]; congr 1; ext k; ring
              rw [hL]
              by_cases hjT : j ∈ T_tight
              · rw [hLv_tight j hjT, mul_zero, add_zero]; exact hxP.2.2 j hj
              · have h1 : |s * ε * P.L j vExt| ≤ 1 - P.L j x := by
                  rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]
                  exact hε2 j hj hjT
                linarith [(abs_le.mp h1).2]
          have hplus := hmem_pm 1 (by norm_num)
          have hminus := hmem_pm (-1) (by norm_num)
          have hseg : x ∈ openSegment ℝ (x + (1 * ε) • vExt) (x + (-1 * ε) • vExt) := by
            refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
            ext k; simp; ring
          have heq := hx.2 hplus hminus hseg
          have : (1 * ε) • vExt = 0 := by
            have := sub_eq_zero.mpr heq.symm
            simpa using this
          rw [one_mul, smul_eq_zero] at this
          rcases this with h | h
          · linarith
          · exact hvExt_ne h
        -- By rank-nullity, |U| ≤ |T_tight|, hence T_tight = U
        have hcard_le : Fintype.card U ≤ Fintype.card T_tight := by
          have := LinearMap.finrank_le_finrank_of_injective hMinj
          simpa only [Module.finrank_pi] using this
        have hTeqU : T_tight = U := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          simpa only [Fintype.card_coe] using hcard_le
        -- Therefore x = P.vertex U by injectivity of M
        let xU : U → ℝ := fun k => x k.1
        let vU : U → ℝ := fun k => P.vertex U k.1
        have hMeq : M xU = M vU := by
          ext ⟨j, hj⟩
          change (∑ k : U, P.aMat j k.1 * x k.1) = ∑ k : U, P.aMat j k.1 * P.vertex U k.1
          have hjU : j ∈ U := (Finset.mem_filter.mp hj).1
          have h1 : ∑ k : U, P.aMat j k.1 * x k.1 = P.L j x := by
            unfold L
            rw [Finset.sum_coe_sort U (fun k => P.aMat j k * x k)]
            apply Finset.sum_subset (Finset.subset_univ U)
            intro k _ hk; rw [hxP.2.1 k hk, mul_zero]
          have h2 : ∑ k : U, P.aMat j k.1 * P.vertex U k.1 = P.L j (P.vertex U) := by
            unfold L
            rw [Finset.sum_coe_sort U (fun k => P.aMat j k * P.vertex U k)]
            apply Finset.sum_subset (Finset.subset_univ U)
            intro k _ hk; rw [vertex, P.zero_of_not_mem U k hk, mul_zero]
          rw [h1, h2, (Finset.mem_filter.mp hj).2, hA U j hjU]
        have hxU_eq := hMinj hMeq
        have hx_eq : x = P.vertex U := by
          ext k
          by_cases hk : k ∈ U
          · exact congr_fun hxU_eq ⟨k, hk⟩
          · rw [hxP.2.1 k hk, vertex, P.zero_of_not_mem U k hk]
        rw [hx_eq]
        exact subset_convexHull ℝ _ ⟨U, Finset.Subset.refl U, rfl⟩

/-- **Lemma 3, Part 2 (Polytope-Dominance "Miracle" Inequality, `lem:miracle`):**
    Under **(A)** and **(B)**, for every `q ∈ ℝ_+^N \ {0}`,
    `V(q) = max_i L_i(q) = max_{j ∈ S(q)} L_j(q)`. -/
theorem lemma3_miracle_inequality [NeZero N] (hA : P.CondA) (hB : P.CondB)
    (q : Fin N → ℝ) (hq_nn : ∀ i, 0 ≤ q i) (hq_nz : ∃ j, 0 < q j) :
    let S := Finset.univ.filter (fun j => 0 < q j)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hq_nz; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    P.lyapV q = S.sup' hSne (fun j => P.L j q) := by
  intro S hSne
  set M := S.sup' hSne (fun j => P.L j q)
  have hMpos : 0 < M := by
    obtain ⟨j0, hj0⟩ := hSne
    have hqj0 : 0 < q j0 := (Finset.mem_filter.mp hj0).2
    have h1 : 0 < P.aMat j0 j0 * q j0 := mul_pos (P.aMat_diag_pos j0) hqj0
    have h2 : P.aMat j0 j0 * q j0 ≤ P.L j0 q := by
      unfold L
      exact Finset.single_le_sum (fun k _ => mul_nonneg (P.aMat_nonneg j0 k) (hq_nn k))
        (Finset.mem_univ j0)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Finset.le_sup' (fun j => P.L j q) hj0)
  let qtilde : Fin N → ℝ := (1 / M) • q
  have hqt_mem : qtilde ∈ P.polytope S := by
    refine ⟨fun j => mul_nonneg (one_div_nonneg.mpr (le_of_lt hMpos)) (hq_nn j), ?_, ?_⟩
    · intro j hj
      have hqj0 : q j = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (hq_nn j)
      simp [qtilde, hqj0]
    · intro j hj
      have hL : P.L j qtilde = P.L j q / M := by
        unfold L qtilde
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hL, div_le_one hMpos]
      exact Finset.le_sup' (fun j => P.L j q) hj
  rw [← P.lemma3_polytope_identity hA hB S] at hqt_mem
  have hLi_le : ∀ i : Fin N, P.L i q ≤ M := by
    intro i
    have hconv : Convex ℝ {x : Fin N → ℝ | P.L i x ≤ 1} := by
      intro x hx y hy a b ha hb hab
      change P.L i (a • x + b • y) ≤ 1
      have hL : P.L i (a • x + b • y) = a * P.L i x + b * P.L i y := by
        unfold L; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; congr 1; ext k; ring
        · rw [Finset.mul_sum]; congr 1; ext k; ring
      rw [hL]; nlinarith [show P.L i x ≤ 1 from hx, show P.L i y ≤ 1 from hy]
    have hsub : P.subCapacityRegion S ⊆ {x : Fin N → ℝ | P.L i x ≤ 1} := by
      unfold subCapacityRegion
      apply convexHull_min _ hconv
      rintro _ ⟨T, _, rfl⟩
      change P.L i (P.vertex T) ≤ 1
      by_cases hi : i ∈ T
      · exact le_of_eq (hA T i hi)
      · exact hB T i hi
    have h1 : P.L i qtilde ≤ 1 := hsub hqt_mem
    have hL : P.L i qtilde = P.L i q / M := by
      unfold L qtilde; simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hL, div_le_one hMpos] at h1
    exact h1
  apply le_antisymm
  · unfold lyapV
    exact Finset.sup'_le _ _ fun i _ => hLi_le i
  · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' (fun i => P.L i q) (Finset.mem_univ j)

/-- Explicit `IsPolyhedron` witness for `P.polytope Finset.univ` (`2 * N` half-spaces). -/
lemma isPolyhedron_polytope_univ : IsPolyhedron (P.polytope Finset.univ) := by
  refine ⟨N + N, fun k j => if h : k.1 < N then
      (if j.1 = k.1 then -1 else 0)
    else
      P.aMat ⟨k.1 - N, by omega⟩ j,
    fun k => if k.1 < N then 0 else 1, ?_⟩
  ext x
  have htrue : (∀ _ : Fin N, True) ↔ True := ⟨fun _ => trivial, fun _ _ => trivial⟩
  simp only [polytope, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    htrue, true_and, true_implies, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnn, hL⟩ k
    split_ifs with hk
    · have hsum : (∑ j : Fin N, (if j.1 = k.1 then (-1 : ℝ) else 0) * x j) =
          -x ⟨k.1, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k.1, hk⟩]
        · simp
        · intro j _ hj
          have : j.1 ≠ k.1 := fun heq => hj (Fin.ext heq)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]; linarith [hnn ⟨k.1, hk⟩]
    · exact hL ⟨k.1 - N, by omega⟩
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hk := h ⟨j.1, by omega⟩
      simp only [j.2, ↓reduceDIte, ↓reduceIte] at hk
      have hsum : (∑ m : Fin N, (if m.1 = j.1 then (-1 : ℝ) else 0) * x m) = -x j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm
          have : m.1 ≠ j.1 := fun heq => hm (Fin.ext heq)
          simp [this]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hsum] at hk; linarith
    · have hk := h ⟨N + j.1, by omega⟩
      have hnot : ¬ (N + j.1 < N) := by omega
      simp only [hnot, ↓reduceDIte, ↓reduceIte] at hk
      have heq : (⟨N + j.1 - N, by omega⟩ : Fin N) = j := by
        apply Fin.ext
        change N + j.val - N = j.val
        omega
      simpa [heq, L] using hk

end MarginalProfile

/-! ### 2. Fluid-Limit Lyapunov ODE (`V(q(T)) = 0` from First Principles) -/

/-- **Fluid-Limit Draining Theorem (Theorem 4 Sufficiency Core, eq. (eq:fluid-ode)):**
    Under **(A)** and **(B)**, if `δ := 1 - V(λ) > 0` and `T := 2 / δ`, then every
    Lipschitz fluid-limit trajectory `(q, u)` with `V(q(0)) = 1` satisfies `V(q(T)) = 0`. -/
theorem fluid_lyap_drains {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (hA : P.CondA) (hB : P.CondB) (lam : Fin N → ℝ)
    (hdelta : 0 < 1 - P.lyapV lam)
    (fl : FluidLimitTrajectory P lam (2 / (1 - P.lyapV lam)))
    (hinit : P.lyapV (fl.q 0) = 1) :
    P.lyapV (fl.q (2 / (1 - P.lyapV lam))) = 0 := by
  let δ := 1 - P.lyapV lam
  generalize hT_def : 2 / (1 - P.lyapV lam) = T at fl ⊢
  have hTpos : 0 < T := by rw [← hT_def]; exact div_pos (by norm_num) hdelta
  -- Continuity of q and f(t) = V(q(t)) on [0, T]
  have hq_cont : ContinuousOn fl.q (Set.Icc 0 T) := by
    obtain ⟨K, hK⟩ := fl.q_lipschitz
    exact hK.continuousOn
  have hL_cont : ∀ i, ContinuousOn (fun t => P.L i (fl.q t)) (Set.Icc 0 T) := by
    intro i
    unfold MarginalProfile.L
    have hgen : ∀ s : Finset (Fin N),
        ContinuousOn (fun t => ∑ j ∈ s, P.aMat i j * fl.q t j) (Set.Icc 0 T) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuousOn_const.mul ((continuous_apply a).comp_continuousOn hq_cont)).add ih
    exact hgen Finset.univ
  have hf_cont : ContinuousOn (fun t => P.lyapV (fl.q t)) (Set.Icc 0 T) := by
    unfold MarginalProfile.lyapV
    have hgen : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
        ContinuousOn (fun t => s.sup' hs (fun i => P.L i (fl.q t))) (Set.Icc 0 T) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        by_cases hse : s.Nonempty
        · have heq : (fun t => (insert a s).sup' hs (fun i => P.L i (fl.q t))) =
              (fun t => max (P.L a (fl.q t)) (s.sup' hse (fun i => P.L i (fl.q t)))) := by
            ext t; exact Finset.sup'_insert hse _
          rw [heq]
          exact ContinuousOn.sup (hL_cont a) (ih hse)
        · rw [Finset.not_nonempty_iff_eq_empty] at hse
          subst hse
          simpa using hL_cont a
    exact hgen Finset.univ Finset.univ_nonempty
  have hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ P.lyapV (fl.q t) := by
    intro t ht
    have h0 : 0 ≤ P.L ⟨0, NeZero.pos N⟩ (fl.q t) := by
      unfold MarginalProfile.L
      exact Finset.sum_nonneg fun j _ => mul_nonneg (P.aMat_nonneg _ j) (fl.q_nonneg t ht j)
    exact le_trans h0 (Finset.le_sup' (fun i => P.L i (fl.q t)) (Finset.mem_univ _))
  -- Key local drift step: at any t₀ ∈ (0, T) with V(q(t₀)) > 0, there is ε > 0 such that
  -- for all s ∈ [t₀ - ε, t₀] ∩ [0, T], V(q(t₀)) - V(q(s)) ≤ -δ * (t₀ - s)
  have hlocal_drift : ∀ t₀ ∈ Set.Ioo 0 T, 0 < P.lyapV (fl.q t₀) →
      ∃ ε > 0, ∀ s ∈ Set.Icc (max 0 (t₀ - ε)) t₀,
        P.lyapV (fl.q t₀) - P.lyapV (fl.q s) ≤ -δ * (t₀ - s) := by
    intro t₀ ht₀ hfpos
    have hq_nz : ∃ j, 0 < fl.q t₀ j := by
      by_contra h0; push_neg at h0
      have hq0 : fl.q t₀ = 0 := by
        ext j; exact le_antisymm (h0 j) (fl.q_nonneg t₀ (Set.Ioo_subset_Icc_self ht₀) j)
      have hV0 : P.lyapV (fl.q t₀) = 0 := by
        rw [hq0]; unfold MarginalProfile.lyapV MarginalProfile.L
        simp
      linarith
    have hmir := P.lemma3_miracle_inequality hA hB (fl.q t₀)
      (fl.q_nonneg t₀ (Set.Ioo_subset_Icc_self ht₀)) hq_nz
    set S0 := Finset.univ.filter (fun j => 0 < fl.q t₀ j)
    have hS0ne : S0.Nonempty := by
      obtain ⟨j, hj⟩ := hq_nz; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.exists_mem_eq_sup' hS0ne (fun j => P.L j (fl.q t₀))
    have hLj_eq : P.L jstar (fl.q t₀) = P.lyapV (fl.q t₀) := by
      rw [hmir]; exact hjstar_eq.symm
    have hqj_pos : 0 < fl.q t₀ jstar := (Finset.mem_filter.mp hjstar_mem).2
    -- By continuity of q_{jstar}, there exists ε > 0 with [t₀ - ε, t₀] ⊆ (0, T) and q_{jstar} > 0
    have hqj_cont : ContinuousWithinAt (fun t => fl.q t jstar) (Set.Icc 0 T) t₀ :=
      ((continuous_apply jstar).comp_continuousOn hq_cont).continuousWithinAt
        (Set.Ioo_subset_Icc_self ht₀)
    have hqj_contAt : ContinuousAt (fun t => fl.q t jstar) t₀ :=
      hqj_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hnhds : ∀ᶠ s in nhds t₀, 0 < fl.q s jstar ∧ s ∈ Set.Ioo 0 T :=
      (hqj_contAt.eventually (lt_mem_nhds hqj_pos)).and (Ioo_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨ε / 2, by linarith, ?_⟩
    intro s hs
    have hs_in : s ∈ Set.Icc 0 T := ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (le_of_lt ht₀.2)⟩
    have ht₀_in : t₀ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht₀
    -- For every S with jstar ∉ S, u_S is constant on [s, t₀]
    have hu_const : ∀ S : Finset (Fin N), jstar ∉ S → fl.u t₀ S = fl.u s S := by
      intro S hjS
      by_cases hst : s = t₀
      · rw [hst]
      · have hslt : s < t₀ := lt_of_le_of_ne hs.2 hst
        have hderiv0 : ∀ r ∈ Set.Icc s t₀, HasDerivAt (fun x => fl.u x S) 0 r := by
          intro r hr
          have hdist : dist r t₀ < ε := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
            have : t₀ - ε / 2 ≤ s := le_trans (le_max_right _ _) hs.1
            linarith [hr.1]
          have hbr := hball hdist
          exact fl.work_conserving r hbr.2 jstar hbr.1 S hjS
        have hcont_u : ContinuousOn (fun x => fl.u x S) (Set.Icc s t₀) :=
          fun r hr => (hderiv0 r hr).continuousAt.continuousWithinAt
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => fl.u x S) (fun _ => 0) hslt
          hcont_u (fun r hr => hderiv0 r (Set.Ioo_subset_Icc_self hr))
        have hsub0 : fl.u t₀ S - fl.u s S = 0 := by
          have hne : t₀ - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hslt)
          exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
        linarith
    -- Compute L_{jstar}(q(t₀)) - L_{jstar}(q(s)) = (L_{jstar}(λ) - 1) * (t₀ - s)
    have hdiff_L : P.L jstar (fl.q t₀) - P.L jstar (fl.q s) =
        (P.L jstar lam - 1) * (t₀ - s) := by
      have hq_diff : ∀ i, fl.q t₀ i - fl.q s i =
          lam i * (t₀ - s) - ∑ S : Finset (Fin N), P.vertex S i * (fl.u t₀ S - fl.u s S) := by
        intro i
        rw [fl.fluid_eq t₀ ht₀_in i, fl.fluid_eq s hs_in i]
        have : ∑ S : Finset (Fin N), P.vertex S i * fl.u t₀ S -
            ∑ S : Finset (Fin N), P.vertex S i * fl.u s S =
            ∑ S : Finset (Fin N), P.vertex S i * (fl.u t₀ S - fl.u s S) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext S; ring
        linarith
      have hL_diff : P.L jstar (fl.q t₀) - P.L jstar (fl.q s) =
          P.L jstar lam * (t₀ - s) -
          ∑ S : Finset (Fin N), P.L jstar (P.vertex S) * (fl.u t₀ S - fl.u s S) := by
        unfold MarginalProfile.L
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin N, (P.aMat jstar i * fl.q t₀ i - P.aMat jstar i * fl.q s i) =
            ∑ i : Fin N, P.aMat jstar i * (fl.q t₀ i - fl.q s i) := by
          congr 1; ext i; ring
        rw [h1]
        have h2 : ∑ i : Fin N, P.aMat jstar i * (fl.q t₀ i - fl.q s i) =
            (∑ i : Fin N, P.aMat jstar i * (lam i * (t₀ - s))) -
            (∑ i : Fin N, P.aMat jstar i * ∑ S : Finset (Fin N), P.vertex S i * (fl.u t₀ S - fl.u s S)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [hq_diff i]; ring
        rw [h2]
        congr 1
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
      rw [hL_diff]
      have hsum_u : ∑ S : Finset (Fin N), P.L jstar (P.vertex S) * (fl.u t₀ S - fl.u s S) =
          t₀ - s := by
        have hsub : ∑ S : Finset (Fin N), P.L jstar (P.vertex S) * (fl.u t₀ S - fl.u s S) =
            ∑ S : Finset (Fin N), (fl.u t₀ S - fl.u s S) := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases hjS : jstar ∈ S
          · rw [hA S jstar hjS, one_mul]
          · rw [hu_const S hjS, sub_self, mul_zero]
        rw [hsub, Finset.sum_sub_distrib, fl.u_sum t₀ ht₀_in, fl.u_sum s hs_in]
      rw [hsum_u]; ring
    have hLj_le : P.L jstar lam ≤ P.lyapV lam :=
      Finset.le_sup' (fun i => P.L i lam) (Finset.mem_univ jstar)
    have hV_ge_s : P.L jstar (fl.q s) ≤ P.lyapV (fl.q s) :=
      Finset.le_sup' (fun i => P.L i (fl.q s)) (Finset.mem_univ jstar)
    rw [← hLj_eq]
    have hts : 0 ≤ t₀ - s := sub_nonneg.mpr hs.2
    nlinarith
  -- Now prove V(q(T)) = 0 by contradiction using the elementary minimum-time argument!
  by_contra hne
  have hfT_pos : 0 < P.lyapV (fl.q T) :=
    lt_of_le_of_ne (hf_nn T (Set.right_mem_Icc.mpr (le_of_lt hTpos))) (Ne.symm hne)
  -- Let t₁ = sup {t ∈ [0, T] : V(q(t)) = 0} if nonempty, else 0
  let Z := {t ∈ Set.Icc 0 T | P.lyapV (fl.q t) = 0}
  classical
  let t₁ : ℝ := if Z.Nonempty then sSup Z else 0
  have hZclosed : IsClosed Z :=
    hf_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  have ht₁_in : t₁ ∈ Set.Icc 0 T := by
    dsimp [t₁]
    split_ifs with hZ
    · have hZbdd : BddAbove Z := ⟨T, fun t ht => ht.1.2⟩
      exact (hZclosed.csSup_mem hZ hZbdd).1
    · exact Set.left_mem_Icc.mpr (le_of_lt hTpos)
  have hf_t₁_le : P.lyapV (fl.q t₁) ≤ 1 := by
    dsimp [t₁]
    split_ifs with hZ
    · have hZbdd : BddAbove Z := ⟨T, fun t ht => ht.1.2⟩
      rw [(hZclosed.csSup_mem hZ hZbdd).2]; norm_num
    · exact le_of_eq hinit
  have hf_t₁_zero_or_zero : t₁ = 0 ∨ P.lyapV (fl.q t₁) = 0 := by
    dsimp [t₁]
    split_ifs with hZ
    · right
      have hZbdd : BddAbove Z := ⟨T, fun t ht => ht.1.2⟩
      exact (hZclosed.csSup_mem hZ hZbdd).2
    · exact Or.inl rfl
  have hf_pos_after : ∀ t ∈ Set.Ioc t₁ T, 0 < P.lyapV (fl.q t) := by
    intro t ht
    have ht_in : t ∈ Set.Icc 0 T := ⟨le_trans ht₁_in.1 (le_of_lt ht.1), ht.2⟩
    refine lt_of_le_of_ne (hf_nn t ht_in) ?_
    intro h0
    have htZ : t ∈ Z := ⟨ht_in, h0.symm⟩
    have hZne : Z.Nonempty := ⟨t, htZ⟩
    have hZbdd : BddAbove Z := ⟨T, fun s hs => hs.1.2⟩
    have hle : t ≤ t₁ := by
      dsimp [t₁]; rw [if_pos hZne]
      exact le_csSup hZbdd htZ
    linarith [ht.1]
  have ht₁_lt_T : t₁ < T := by
    refine lt_of_le_of_ne ht₁_in.2 ?_
    intro heq
    rcases hf_t₁_zero_or_zero with h0 | h0
    · linarith
    · rw [heq] at h0; linarith
  -- Show for every t' ∈ (t₁, T) and η > 0, V(q(t')) + δ (t' - t₁) ≤ V(q(t₁)) + η
  have hmain : ∀ t' ∈ Set.Ioo t₁ T, ∀ η > 0,
      P.lyapV (fl.q t') + δ * (t' - t₁) ≤ P.lyapV (fl.q t₁) + η := by
    intro t' ht' η hη
    by_contra hgt
    push_neg at hgt
    let g : ℝ → ℝ := fun t => P.lyapV (fl.q t) + δ * (t - t₁)
    have hg_cont : ContinuousOn g (Set.Icc t₁ t') := by
      have hsub : Set.Icc t₁ t' ⊆ Set.Icc 0 T :=
        fun t ht => ⟨le_trans ht₁_in.1 ht.1, le_trans ht.2 (le_of_lt ht'.2)⟩
      exact (hf_cont.mono hsub).add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    let K := {t ∈ Set.Icc t₁ t' | P.lyapV (fl.q t₁) + η ≤ g t}
    have hKclosed : IsClosed K :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hKne : K.Nonempty := ⟨t', ⟨le_of_lt ht'.1, le_rfl⟩, le_of_lt hgt⟩
    have hKbdd : BddBelow K := ⟨t₁, fun t ht => ht.1.1⟩
    set t₀ := sInf K
    have ht₀_mem : t₀ ∈ K := hKclosed.csInf_mem hKne hKbdd
    have ht₀_gt : t₁ < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 ?_
      intro heq
      have h1 := ht₀_mem.2
      rw [← heq] at h1
      dsimp [g] at h1; linarith
    have ht₀_oo : t₀ ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_lt ht₁_in.1 ht₀_gt, lt_of_le_of_lt ht₀_mem.1.2 ht'.2⟩
    have hf_t₀_pos : 0 < P.lyapV (fl.q t₀) :=
      hf_pos_after t₀ ⟨ht₀_gt, le_of_lt ht₀_oo.2⟩
    obtain ⟨ε, hε, hstep⟩ := hlocal_drift t₀ ht₀_oo hf_t₀_pos
    let s := (max t₁ (t₀ - ε) + t₀) / 2
    have hs_lt : s < t₀ := by
      dsimp [s]; linarith [max_lt ht₀_gt (show t₀ - ε < t₀ by linarith)]
    have hs_ge_t₁ : t₁ ≤ s := by
      dsimp [s]; linarith [le_max_left t₁ (t₀ - ε), ht₀_gt]
    have hs_in : s ∈ Set.Icc (max 0 (t₀ - ε)) t₀ := by
      refine ⟨?_, le_of_lt hs_lt⟩
      have h1 : max 0 (t₀ - ε) ≤ max t₁ (t₀ - ε) := max_le_max_right _ ht₁_in.1
      dsimp [s]; linarith [max_lt ht₀_gt (show t₀ - ε < t₀ by linarith)]
    have hgs_lt : g s < P.lyapV (fl.q t₁) + η := by
      by_contra hge; push_neg at hge
      have hsK : s ∈ K := ⟨⟨hs_ge_t₁, le_trans (le_of_lt hs_lt) ht₀_mem.1.2⟩, hge⟩
      have : t₀ ≤ s := csInf_le hKbdd hsK
      linarith
    have hdrift := hstep s hs_in
    have hgt₀_le : g t₀ ≤ g s := by dsimp [g]; linarith
    linarith [ht₀_mem.2]
  -- Let t' → T and η → 0
  have hT_bound : P.lyapV (fl.q T) + δ * (T - t₁) ≤ P.lyapV (fl.q t₁) := by
    by_contra hgt; push_neg at hgt
    set gap := (P.lyapV (fl.q T) + δ * (T - t₁)) - P.lyapV (fl.q t₁)
    have hgap : 0 < gap := sub_pos.mpr hgt
    have hg_cont : ContinuousWithinAt (fun t => P.lyapV (fl.q t) + δ * (t - t₁)) (Set.Icc 0 T) T :=
      (hf_cont.continuousWithinAt (Set.right_mem_Icc.mpr (le_of_lt hTpos))).add
        (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
    have hev := hg_cont.eventually (lt_mem_nhds (show P.lyapV (fl.q t₁) + gap / 2 <
        P.lyapV (fl.q T) + δ * (T - t₁) by dsimp [gap]; linarith))
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ρ, hρ, hρ_ball⟩ := hev
    let t' := max ((t₁ + T) / 2) (T - ρ / 2)
    have ht'_oo : t' ∈ Set.Ioo t₁ T := by
      refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · exact max_lt (by linarith) (by linarith)
    have ht'_in : t' ∈ Set.Icc 0 T := ⟨le_trans ht₁_in.1 (le_of_lt ht'_oo.1), le_of_lt ht'_oo.2⟩
    have ht'_dist : dist t' T < ρ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht'_oo.2])]
      have : T - ρ / 2 ≤ t' := le_max_right _ _
      linarith
    have h1 : P.lyapV (fl.q t₁) + gap / 2 < P.lyapV (fl.q t') + δ * (t' - t₁) :=
      hρ_ball ⟨ht'_dist, ht'_in⟩
    have h2 := hmain t' ht'_oo (gap / 2) (by linarith)
    linarith
  rcases hf_t₁_zero_or_zero with h0 | h0
  · rw [h0, sub_zero] at hT_bound
    have hδT : δ * T = 2 := by rw [← hT_def]; dsimp [δ]; field_simp [ne_of_gt hdelta]
    linarith [hinit]
  · rw [h0] at hT_bound
    have : 0 ≤ δ * (T - t₁) := mul_nonneg (le_of_lt hdelta) (by linarith)
    linarith

/-! ### 3. Theorem 4: Complete Asymmetric `N ≥ 2` MAC-Optimality Characterization -/

set_option maxHeartbeats 800000 in
/-- Necessity `(3) → (5)` of Theorem 4: if `S_ALOHA = C`, then **(A)** and **(B)** hold. -/
theorem theorem4_necessity {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (hA : AlohaStabilityInput)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hmac : hA.stabUnion C = C.capacityRegion) :
    let P := MarginalProfile.ofChannel C hpos hmono
    P.CondA ∧ P.CondB := by
  intro P
  -- Helper: any convex combination of vertices of subsets of U lies in C = stabUnion C
  have hsubCap_subset : ∀ U : Finset (Fin N), P.subCapacityRegion U ⊆ hA.stabUnion C := by
    intro U
    rw [hmac]
    unfold MarginalProfile.subCapacityRegion MprChannel.capacityRegion
    apply convexHull_mono
    rintro _ ⟨T, _, rfl⟩
    refine ⟨T, ?_⟩
    ext i
    simp [P, MarginalProfile.ofChannel, MarginalProfile.vertex, C.vertex_eq_marginal]
  -- Helper: P.vertex S = C.vertex S
  have hVeq : ∀ S, P.vertex S = C.vertex S := fun S => by
    ext i; simp [P, MarginalProfile.ofChannel, MarginalProfile.vertex, C.vertex_eq_marginal]
  -- Strong induction on k = |S| ≥ 1: for every S with |S| = k and every i ∈ S,
  -- L_i(v(S)) = 1 and L_i(v(S \ {i})) ≤ 1
  have hind : ∀ k : ℕ, 1 ≤ k → ∀ S : Finset (Fin N), S.card = k →
      ∀ i ∈ S, P.L i (P.vertex S) = 1 ∧ P.L i (P.vertex (S.erase i)) ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk S hScard i hiS
      by_cases hk1 : k = 1
      · -- Base k = 1: S = {i}
        have hSeq : S = {i} := Finset.card_eq_one.mp (hScard.trans hk1) |> fun ⟨a, ha⟩ => by
          rw [ha] at hiS; simp at hiS; rw [ha, hiS]
        subst hSeq
        refine ⟨P.L_singleton_self i, ?_⟩
        rw [Finset.erase_singleton]
        unfold MarginalProfile.L MarginalProfile.vertex
        simp [P.zero_of_not_mem ∅]
      · by_cases hk2 : k = 2
        · -- Base k = 2: S = {i, j} with i ≠ j
          have hcard_er : (S.erase i).card = 1 := by
            rw [Finset.card_erase_of_mem hiS, hScard, hk2]
          obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard_er
          have hjS : j ∈ S := Finset.mem_of_mem_erase (by rw [hj_eq]; exact Finset.mem_singleton_self j)
          have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase (by rw [hj_eq]; exact Finset.mem_singleton_self j))
          have hSeq : S = {i, j} := by
            ext x
            by_cases hxi : x = i
            · subst hxi; simp [hiS]
            · constructor
              · intro hx
                have : x ∈ S.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
                rw [hj_eq, Finset.mem_singleton] at this
                simp [this]
              · intro hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
          rw [hSeq, Finset.erase_insert (by simp [hij])]
          refine ⟨P.L_pair_self hij, ?_⟩
          -- Prove L_i(v({j})) ≤ 1 (equivalently D_{ij} ≥ 1) using Lemma 2 (Type I)
          by_contra hgt
          push_neg at hgt
          have hDlt : P.D_pair i j < 1 := by
            by_contra hge; push_neg at hge
            linarith [(P.L_singleton_other_le_one_iff hij).mpr hge]
          -- Supporting hyperplane c_i = 1/q_{i|{i}}, c_j = 1/q_{j|{j}} on U = {i, j}
          let U : Finset (Fin N) := {i, j}
          let c : Fin N → ℝ := fun r => if r = i then 1 / P.q {i} i else if r = j then 1 / P.q {j} j else 0
          have hqi : 0 < P.q {i} i := P.pos {i} i (Finset.mem_singleton_self i)
          have hqj : 0 < P.q {j} j := P.pos {j} j (Finset.mem_singleton_self j)
          have hcv : ∀ T : Finset (Fin N), T ⊆ U →
              ∑ r ∈ U, c r * C.vertex T r =
                P.q T i / P.q {i} i + P.q T j / P.q {j} j := by
            intro T _
            rw [Finset.sum_pair hij]
            simp only [c, ↓reduceIte, hij.symm, ← hVeq, MarginalProfile.vertex]
            ring
          have hsupp : ∀ T : Finset (Fin N), T ⊆ U → (∑ r ∈ U, c r * C.vertex T r) ≤ 1 := by
            intro T hTU
            rw [hcv T hTU]
            by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T
            · have hTUeq : T = {i, j} := by
                apply Finset.Subset.antisymm hTU
                intro x hx
                change x ∈ ({i, j} : Finset (Fin N)) at hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              rw [hTUeq]; exact le_of_lt hDlt
            · have hTeq : T = {i} := by
                apply Finset.Subset.antisymm
                · intro x hx; have := hTU hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl
                  · exact Finset.mem_singleton_self _
                  · exact absurd hx hjT
                · exact Finset.singleton_subset_iff.mpr hiT
              rw [hTeq, P.zero_of_not_mem {i} j (by simp [hij.symm]), zero_div, add_zero,
                div_self (ne_of_gt hqi)]
            · have hTeq : T = {j} := by
                apply Finset.Subset.antisymm
                · intro x hx; have := hTU hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl
                  · exact absurd hx hiT
                  · exact Finset.mem_singleton_self _
                · exact Finset.singleton_subset_iff.mpr hjT
              rw [hTeq, P.zero_of_not_mem {j} i (by simp [hij]), zero_div, zero_add,
                div_self (ne_of_gt hqj)]
            · rw [P.zero_of_not_mem T i hiT, P.zero_of_not_mem T j hjT]; norm_num
          let lamStar : Fin N → ℝ := (1 / 2 : ℝ) • P.vertex {i} + (1 / 2 : ℝ) • P.vertex {j}
          have hlam_mem : lamStar ∈ hA.stabUnion C := by
            apply hsubCap_subset U
            apply convex_convexHull ℝ _
            · exact subset_convexHull ℝ _ ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j}), rfl⟩
            · exact subset_convexHull ℝ _ ⟨{j}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)), rfl⟩
            · norm_num
            · norm_num
            · norm_num
          have hlam_pos : ∀ r ∈ U, 0 < lamStar r := by
            intro r hr
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MarginalProfile.vertex,
                P.zero_of_not_mem {j} r (by simp [hij]), mul_zero, add_zero]
              linarith
            · simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MarginalProfile.vertex,
                P.zero_of_not_mem {i} r (by simp [hij.symm]), mul_zero, zero_add]
              linarith
          have hlam_zero : ∀ r, r ∉ U → lamStar r = 0 := by
            intro r hr
            have hri : r ≠ i := fun h => hr (by simp [U, h])
            have hrj : r ≠ j := fun h => hr (by simp [U, h])
            simp [lamStar, MarginalProfile.vertex, P.zero_of_not_mem {i} r (by simp [hri]),
              P.zero_of_not_mem {j} r (by simp [hrj])]
          have hface_eq : ∑ r ∈ U, c r * lamStar r = 1 := by
            rw [Finset.sum_pair hij]
            simp only [c, lamStar, ↓reduceIte, hij.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              MarginalProfile.vertex, P.zero_of_not_mem {j} i (by simp [hij]),
              P.zero_of_not_mem {i} j (by simp [hij.symm]), mul_zero, add_zero, zero_add]
            have h1 := ne_of_gt hqi; have h2 := ne_of_gt hqj
            field_simp; ring
          obtain ⟨lamSeq, pSeq, snap, rhoPosLim, _, hlam_tend, hp_bound, hrhoPos, _⟩ :=
            hA.stationary_seq_of_mem C U lamStar hlam_mem hlam_pos hlam_zero
          have hUinF := (lemma2_typeI_subsystem hN C hpos hmono U c hsupp lamSeq lamStar pSeq snap
            rhoPosLim hlam_tend hlam_pos hlam_zero hp_bound hrhoPos hface_eq).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hUinF
          have hD1 : P.D_pair i j = 1 := by
            have := hUinF.2
            rw [hcv U (Finset.Subset.refl U)] at this
            exact this
          linarith
        · -- Inductive step k ≥ 3
          have hk3 : 3 ≤ k := by omega
          -- From IH: for every proper subset T ⊂ S, if T ≠ S.erase i then L_i(v(T)) ≤ 1 (with = if i ∈ T)
          have hIH_prop : ∀ T : Finset (Fin N), T ⊂ S →
              (i ∈ T → P.L i (P.vertex T) = 1) ∧
              (i ∉ T → T ≠ S.erase i → P.L i (P.vertex T) ≤ 1) := by
            intro T hTS
            refine ⟨fun hiT => ?_, fun hiT hTne => ?_⟩
            · have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hiT⟩
              have hTlt : T.card < k := by rw [← hScard]; exact Finset.card_lt_card hTS
              exact (ih T.card hTlt hTpos T rfl i hiT).1
            · let T' := insert i T
              have hT'sub : T' ⊆ S := Finset.insert_subset hiS hTS.1
              have hT'ne : T' ≠ S := by
                intro heq
                apply hTne
                rw [← heq, Finset.erase_insert hiT]
              have hT'lt : T'.card < k := by
                rw [← hScard]
                exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'sub, hT'ne⟩)
              have hT'pos : 1 ≤ T'.card := Finset.one_le_card.mpr ⟨i, Finset.mem_insert_self i T⟩
              have hres := (ih T'.card hT'lt hT'pos T' rfl i (Finset.mem_insert_self i T)).2
              rwa [Finset.erase_insert hiT] at hres
          -- Case 1: L_i(v(S)) < 1 and L_i(v(S.erase i)) ≤ 1 is impossible by Type I
          have hnot_case1 : ¬ (P.L i (P.vertex S) < 1 ∧ P.L i (P.vertex (S.erase i)) ≤ 1) := by
            rintro ⟨hLS_lt, hLe_le⟩
            let c : Fin N → ℝ := fun r => P.aMat i r
            have hcv : ∀ T : Finset (Fin N), T ⊆ S → ∑ r ∈ S, c r * C.vertex T r = P.L i (P.vertex T) := by
              intro T hTS
              unfold MarginalProfile.L
              simp_rw [← hVeq]
              apply Finset.sum_subset (Finset.subset_univ S)
              intro r _ hr
              rw [MarginalProfile.vertex, P.zero_of_not_mem T r (fun h => hr (hTS h)), mul_zero]
            have hsupp : ∀ T : Finset (Fin N), T ⊆ S → (∑ r ∈ S, c r * C.vertex T r) ≤ 1 := by
              intro T hTS
              rw [hcv T hTS]
              by_cases hTeq : T = S
              · rw [hTeq]; exact le_of_lt hLS_lt
              · have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTeq⟩
                by_cases hiT : i ∈ T
                · exact le_of_eq ((hIH_prop T hTss).1 hiT)
                · by_cases hTer : T = S.erase i
                  · rw [hTer]; exact hLe_le
                  · exact (hIH_prop T hTss).2 hiT hTer
            -- lamStar = (1 / (k - 1)) ∑_{j ∈ S.erase i} v({i, j})
            have hcard_er : (S.erase i).card = k - 1 := by
              rw [Finset.card_erase_of_mem hiS, hScard]
            have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
            let lamStar : Fin N → ℝ := fun r =>
              (1 / ((k - 1 : ℕ) : ℝ)) * ∑ j ∈ S.erase i, P.vertex {i, j} r
            have hlam_mem : lamStar ∈ hA.stabUnion C := by
              apply hsubCap_subset S
              have hcomb : lamStar = (S.erase i).centerMass (fun _ => (1 / ((k - 1 : ℕ) : ℝ)))
                  (fun j => P.vertex {i, j}) := by
                ext r
                rw [Finset.centerMass_eq_of_sum_1]
                · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lamStar, Finset.mul_sum]
                · rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
                  field_simp [ne_of_gt hkm1_pos]
              rw [hcomb]
              apply Finset.centerMass_mem_convexHull
              · intro j _; positivity
              · rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
                have : 0 < ((k - 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) := by
                  rw [mul_one_div_cancel (ne_of_gt hkm1_pos)]; norm_num
                exact this
              · intro j hj
                exact ⟨{i, j}, Finset.insert_subset hiS (Finset.singleton_subset_iff.mpr
                  (Finset.mem_of_mem_erase hj)), rfl⟩
            have hlam_pos : ∀ r ∈ S, 0 < lamStar r := by
              intro r hr
              apply mul_pos (one_div_pos.mpr hkm1_pos)
              by_cases hri : r = i
              · subst hri
                have hne : (S.erase r).Nonempty := Finset.card_pos.mp (by omega)
                apply Finset.sum_pos
                · intro j _; exact P.pos {r, j} r (by simp)
                · exact hne
              · have hr_er : r ∈ S.erase i := Finset.mem_erase.mpr ⟨hri, hr⟩
                have hpos_r : 0 < P.vertex {i, r} r := P.pos {i, r} r (by simp)
                exact lt_of_lt_of_le hpos_r (Finset.single_le_sum (fun j _ => by
                  by_cases h : r ∈ ({i, j} : Finset (Fin N))
                  · exact le_of_lt (P.pos _ r h)
                  · change 0 ≤ P.q {i, j} r; rw [P.zero_of_not_mem _ r h]) hr_er)
            have hlam_zero : ∀ r, r ∉ S → lamStar r = 0 := by
              intro r hr
              have h0 : ∑ j ∈ S.erase i, P.vertex {i, j} r = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hne1 : r ≠ i := fun h => hr (h ▸ hiS)
                have hne2 : r ≠ j := fun h => hr (h ▸ Finset.mem_of_mem_erase hj)
                exact P.zero_of_not_mem {i, j} r (by simp [hne1, hne2])
              simp [lamStar, h0]
            have hface_eq : ∑ r ∈ S, c r * lamStar r = 1 := by
              have h1 : ∑ r ∈ S, c r * lamStar r =
                  (1 / ((k - 1 : ℕ) : ℝ)) * ∑ j ∈ S.erase i, P.L i (P.vertex {i, j}) := by
                simp_rw [lamStar, mul_left_comm (c _), Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro j hj
                rw [← Finset.mul_sum, ← hcv {i, j} (Finset.insert_subset hiS (Finset.singleton_subset_iff.mpr
                  (Finset.mem_of_mem_erase hj)))]
                congr 1; apply Finset.sum_congr rfl; intro r _; rw [hVeq]
              rw [h1]
              have hsum1 : ∑ j ∈ S.erase i, P.L i (P.vertex {i, j}) = ((k - 1 : ℕ) : ℝ) := by
                have hpt : ∀ j ∈ S.erase i, P.L i (P.vertex {i, j}) = 1 := fun j hj =>
                  P.L_pair_self (Ne.symm (Finset.ne_of_mem_erase hj))
                rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one]
              rw [hsum1, one_div_mul_cancel (ne_of_gt hkm1_pos)]
            obtain ⟨lamSeq, pSeq, snap, rhoPosLim, _, hlam_tend, hp_bound, hrhoPos, _⟩ :=
              hA.stationary_seq_of_mem C S lamStar hlam_mem hlam_pos hlam_zero
            have hSinF := (lemma2_typeI_subsystem hN C hpos hmono S c hsupp lamSeq lamStar pSeq snap
              rhoPosLim hlam_tend hlam_pos hlam_zero hp_bound hrhoPos hface_eq).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSinF
            rw [hcv S (Finset.Subset.refl S)] at hSinF
            linarith [hSinF.2]
          -- Case 2: max(L_i(v(S)), L_i(v(S.erase i))) > 1 is impossible by Type II
          have hnot_case2 : ¬ (1 < max (P.L i (P.vertex S)) (P.L i (P.vertex (S.erase i)))) := by
            intro hmax_gt
            -- First show q_{i|S} < q_{i|{i}} strictly
            have hqi_gt : P.q S i < P.q {i} i := by
              refine lt_of_le_of_ne (P.mono (Finset.singleton_subset_iff.mpr hiS) i
                (Finset.mem_singleton_self i)) ?_
              intro heq
              have haij0 : ∀ j ∈ S.erase i, P.aMat i j = 0 := by
                intro j hj
                have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
                have hle1 : P.q {i, j} i ≤ P.q {i} i :=
                  P.mono (by intro x hx; simp at hx; subst hx; simp) i (Finset.mem_singleton_self i)
                have hge1 : P.q S i ≤ P.q {i, j} i :=
                  P.mono (Finset.insert_subset hiS (Finset.singleton_subset_iff.mpr
                    (Finset.mem_of_mem_erase hj))) i (by simp)
                have hqij : P.q {i, j} i = P.q {i} i := le_antisymm hle1 (heq ▸ hge1)
                rw [P.aMat_offdiag hij, hqij, sub_self, zero_div]
              have hLS1 : P.L i (P.vertex S) = 1 := by
                rw [P.L_vertex, ← Finset.add_sum_erase _ _ hiS]
                have h0 : ∑ j ∈ S.erase i, P.aMat i j * P.q S j = 0 :=
                  Finset.sum_eq_zero fun j hj => by rw [haij0 j hj, zero_mul]
                rw [h0, add_zero, P.aMat_diag, heq, one_div_mul_cancel (ne_of_gt (P.pos {i} i
                  (Finset.mem_singleton_self i)))]
              have hLe0 : P.L i (P.vertex (S.erase i)) = 0 := by
                rw [P.L_vertex]
                exact Finset.sum_eq_zero fun j hj => by rw [haij0 j hj, zero_mul]
              rw [hLS1, hLe0] at hmax_gt
              norm_num at hmax_gt
            -- Define t* > 0
            have hden1 : 0 < ∑ j ∈ S.erase i, P.q S j :=
              Finset.sum_pos (fun j hj => P.pos S j (Finset.mem_of_mem_erase hj))
                (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiS, hScard]; omega))
            have hden2 : 0 < ∑ j ∈ S.erase i, P.q (S.erase i) j :=
              Finset.sum_pos (fun j hj => P.pos (S.erase i) j hj)
                (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiS, hScard]; omega))
            set t1 := (P.L i (P.vertex S) - 1) / ∑ j ∈ S.erase i, P.q S j
            set t2 := (P.L i (P.vertex (S.erase i)) - 1) / ∑ j ∈ S.erase i, P.q (S.erase i) j
            set tStar := max t1 t2
            have htStar_pos : 0 < tStar := by
              rcases lt_max_iff.mp hmax_gt with h1 | h2
              · exact lt_of_lt_of_le (div_pos (sub_pos.mpr h1) hden1) (le_max_left _ _)
              · exact lt_of_lt_of_le (div_pos (sub_pos.mpr h2) hden2) (le_max_right _ _)
            let c : Fin N → ℝ := fun r => if r = i then P.aMat i i else P.aMat i r - tStar
            have hcv : ∀ T : Finset (Fin N), T ⊆ S →
                ∑ r ∈ S, c r * C.vertex T r =
                  P.L i (P.vertex T) - tStar * ∑ j ∈ T.erase i, P.q T j := by
              intro T hTS
              have h1 : ∑ r ∈ S, c r * C.vertex T r = ∑ r ∈ T, c r * P.q T r := by
                simp_rw [← hVeq, MarginalProfile.vertex]
                symm
                apply Finset.sum_subset hTS
                intro r _ hr; rw [P.zero_of_not_mem T r hr, mul_zero]
              rw [h1, P.L_vertex]
              have h2 : ∑ r ∈ T, c r * P.q T r =
                  (∑ r ∈ T, P.aMat i r * P.q T r) - tStar * ∑ j ∈ T.erase i, P.q T j := by
                by_cases hiT : i ∈ T
                · rw [← Finset.add_sum_erase _ _ hiT, ← Finset.add_sum_erase _ _ hiT]
                  simp only [c, ↓reduceIte]
                  have her : ∑ j ∈ T.erase i, (if j = i then P.aMat i i else P.aMat i j - tStar) * P.q T j =
                      (∑ j ∈ T.erase i, P.aMat i j * P.q T j) - tStar * ∑ j ∈ T.erase i, P.q T j := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl; intro j hj
                    rw [if_neg (Finset.ne_of_mem_erase hj)]; ring
                  rw [her]; ring
                · rw [Finset.erase_eq_of_notMem hiT, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl; intro j hj
                  have hji : j ≠ i := fun h => hiT (h ▸ hj)
                  simp only [c, hji, ↓reduceIte]; ring
              exact h2
            -- Check c^T v(T) ≤ 1 for all T ⊆ S, with strict < 1 outside {{i}, S.erase i, S}
            have hsupp : ∀ T : Finset (Fin N), T ⊆ S → (∑ r ∈ S, c r * C.vertex T r) ≤ 1 := by
              intro T hTS
              rw [hcv T hTS]
              by_cases hTeqS : T = S
              · rw [hTeqS]
                have hle : t1 ≤ tStar := le_max_left _ _
                have := (div_le_iff₀ hden1).mp hle
                linarith
              · by_cases hTeqEr : T = S.erase i
                · rw [hTeqEr, Finset.erase_idem]
                  have hle : t2 ≤ tStar := le_max_right _ _
                  have := (div_le_iff₀ hden2).mp hle
                  linarith
                · have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTeqS⟩
                  have hL_le : P.L i (P.vertex T) ≤ 1 := by
                    by_cases hiT : i ∈ T
                    · exact le_of_eq ((hIH_prop T hTss).1 hiT)
                    · exact (hIH_prop T hTss).2 hiT hTeqEr
                  have hsum_nn : 0 ≤ ∑ j ∈ T.erase i, P.q T j :=
                    Finset.sum_nonneg fun j hj => le_of_lt (P.pos T j (Finset.mem_of_mem_erase hj))
                  nlinarith
            set F := Finset.univ.filter (fun T : Finset (Fin N) =>
              T ⊆ S ∧ ∑ r ∈ S, c r * C.vertex T r = 1)
            have hF_sub : ∀ T ∈ F, T = {i} ∨ T = S.erase i ∨ T = S := by
              intro T hTF
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hTF
              by_cases hTeqS : T = S
              · exact Or.inr (Or.inr hTeqS)
              · by_cases hTeqEr : T = S.erase i
                · exact Or.inr (Or.inl hTeqEr)
                · by_cases hTeqI : T = {i}
                  · exact Or.inl hTeqI
                  · exfalso
                    have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTF.1, hTeqS⟩
                    have hL_le : P.L i (P.vertex T) ≤ 1 := by
                      by_cases hiT : i ∈ T
                      · exact le_of_eq ((hIH_prop T hTss).1 hiT)
                      · exact (hIH_prop T hTss).2 hiT hTeqEr
                    rw [hcv T hTF.1] at hTF
                    by_cases hTer_ne : (T.erase i).Nonempty
                    · have hsum_pos : 0 < ∑ j ∈ T.erase i, P.q T j :=
                        Finset.sum_pos (fun j hj => P.pos T j (Finset.mem_of_mem_erase hj)) hTer_ne
                      nlinarith [hTF.2]
                    · rw [Finset.not_nonempty_iff_eq_empty] at hTer_ne
                      -- T.erase i = ∅ and T ≠ {i} implies T = ∅
                      have hTempty : T = ∅ := by
                        by_cases hiT : i ∈ T
                        · exfalso; apply hTeqI
                          ext x; constructor
                          · intro hx; by_cases hxi : x = i
                            · simp [hxi]
                            · exfalso
                              have : x ∈ T.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
                              rw [hTer_ne] at this; exact Finset.notMem_empty x this
                          · intro hx; simp at hx; subst hx; exact hiT
                        · rwa [Finset.erase_eq_of_notMem hiT] at hTer_ne
                      rw [hTempty] at hTF
                      simp [MarginalProfile.L, MarginalProfile.vertex, P.zero_of_not_mem ∅] at hTF
            -- S* ∈ {S.erase i, S} attains equality
            have ⟨Sstar, hSstar_choice, hSstar_F⟩ :
                ∃ Sstar, (Sstar = S.erase i ∨ Sstar = S) ∧ Sstar ∈ F := by
              by_cases h12 : t2 ≤ t1
              · refine ⟨S, Or.inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.refl S, ?_⟩⟩
                rw [hcv S (Finset.Subset.refl S)]
                have htS : tStar = t1 := max_eq_left h12
                rw [htS]; dsimp [t1]; rw [div_mul_cancel₀ _ (ne_of_gt hden1)]; ring
              · refine ⟨S.erase i, Or.inl rfl, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Finset.erase_subset i S, ?_⟩⟩
                rw [hcv (S.erase i) (Finset.erase_subset i S), Finset.erase_idem]
                have htS : tStar = t2 := max_eq_right (le_of_not_ge h12)
                rw [htS]; dsimp [t2]; rw [div_mul_cancel₀ _ (ne_of_gt hden2)]; ring
            have hi_in_F : ({i} : Finset (Fin N)) ∈ F := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_subset_iff.mpr hiS, ?_⟩
              rw [hcv {i} (Finset.singleton_subset_iff.mpr hiS), Finset.erase_singleton,
                Finset.sum_empty, mul_zero, sub_zero, P.L_singleton_self i]
            -- Pick distinct j, l ∈ S.erase i (since |S.erase i| = k - 1 ≥ 2)
            have her_ge2 : 2 ≤ (S.erase i).card := by
              rw [Finset.card_erase_of_mem hiS, hScard]; omega
            obtain ⟨j, hj_er, l, hl_er, hjl⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase i).card)
            have hsync : ∀ T ∈ F, j ∈ T ↔ l ∈ T := by
              intro T hTF
              rcases hF_sub T hTF with rfl | rfl | rfl
              · have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
                have hli : l ≠ i := Finset.ne_of_mem_erase hl_er
                simp [hji, hli]
              · simp [hj_er, hl_er]
              · simp [Finset.mem_of_mem_erase hj_er, Finset.mem_of_mem_erase hl_er]
            -- Choose ε ∈ (0, 1) small enough
            have hqSstar_le : P.q Sstar i ≤ P.q S i := by
              rcases hSstar_choice with hSe | hSe
              · rw [hSe, P.zero_of_not_mem (S.erase i) i (Finset.notMem_erase i S)]
                exact le_of_lt (P.pos S i hiS)
              · rw [hSe]
            have hgap_pos : 0 < P.q {i} i - P.q S i := sub_pos.mpr hqi_gt
            set ε : ℝ := min (1 / 2) ((P.q {i} i - P.q S i) / (2 * P.q {i} i))
            have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hgap_pos
              (mul_pos (by norm_num) (P.pos {i} i (Finset.mem_singleton_self i))))
            have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            let lamStar : Fin N → ℝ := (1 - ε) • P.vertex {i} + ε • P.vertex Sstar
            have hSstar_sub : Sstar ⊆ S := by
              rcases hSstar_choice with hSe | hSe
              · rw [hSe]; exact Finset.erase_subset i S
              · rw [hSe]
            have hlam_mem : lamStar ∈ hA.stabUnion C := by
              apply hsubCap_subset S
              apply convex_convexHull ℝ _
              · exact subset_convexHull ℝ _ ⟨{i}, Finset.singleton_subset_iff.mpr hiS, rfl⟩
              · exact subset_convexHull ℝ _ ⟨Sstar, hSstar_sub, rfl⟩
              · linarith
              · linarith
              · ring
            have hlam_i_gt : P.q S i < lamStar i := by
              simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MarginalProfile.vertex]
              have hε_le : ε ≤ (P.q {i} i - P.q S i) / (2 * P.q {i} i) := min_le_right _ _
              have hqi_pos := P.pos {i} i (Finset.mem_singleton_self i)
              have h1 : ε * P.q {i} i ≤ (P.q {i} i - P.q S i) / 2 := by
                have := (le_div_iff₀ (by linarith : 0 < 2 * P.q {i} i)).mp hε_le
                linarith
              have hqSstar_nn : 0 ≤ P.q Sstar i := by
                by_cases h : i ∈ Sstar
                · exact le_of_lt (P.pos Sstar i h)
                · rw [P.zero_of_not_mem Sstar i h]
              nlinarith
            have hlam_pos : ∀ r ∈ S, 0 < lamStar r := by
              intro r hr
              by_cases hri : r = i
              · subst hri; exact lt_trans (P.pos S r hiS) hlam_i_gt
              · have hrSstar : r ∈ Sstar := by
                  rcases hSstar_choice with hSe | hSe
                  · rw [hSe]; exact Finset.mem_erase.mpr ⟨hri, hr⟩
                  · rw [hSe]; exact hr
                simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  MarginalProfile.vertex, P.zero_of_not_mem {i} r (by simp [hri]), mul_zero, zero_add]
                exact mul_pos hε0 (P.pos Sstar r hrSstar)
            have hlam_lt1 : ∀ r ∈ S, lamStar r < 1 := by
              intro r hr
              by_cases hri : r = i
              · rw [hri]
                simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MarginalProfile.vertex]
                have hle1 : P.q {i} i ≤ 1 := P.le_one {i} i (Finset.mem_singleton_self i)
                have hlt1 : P.q Sstar i < 1 := lt_of_lt_of_le (lt_of_le_of_lt hqSstar_le hqi_gt) hle1
                nlinarith
              · simp only [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MarginalProfile.vertex,
                  P.zero_of_not_mem {i} r (by simp [hri]), mul_zero, zero_add]
                have hle1 : P.q Sstar r ≤ 1 := by
                  by_cases h : r ∈ Sstar
                  · exact P.le_one Sstar r h
                  · rw [P.zero_of_not_mem Sstar r h]; norm_num
                nlinarith
            have hlam_zero : ∀ r, r ∉ S → lamStar r = 0 := by
              intro r hr
              have hri : r ≠ i := fun h => hr (h ▸ hiS)
              have hrSs : r ∉ Sstar := by
                rcases hSstar_choice with hSe | hSe
                · rw [hSe]; exact fun h => hr (Finset.mem_of_mem_erase h)
                · rw [hSe]; exact hr
              simp [lamStar, MarginalProfile.vertex, P.zero_of_not_mem {i} r (by simp [hri]),
                P.zero_of_not_mem Sstar r hrSs]
            have hface_eq : ∑ r ∈ S, c r * lamStar r = 1 := by
              have h1 : ∑ r ∈ S, c r * lamStar r =
                  (1 - ε) * (∑ r ∈ S, c r * C.vertex {i} r) +
                  ε * (∑ r ∈ S, c r * C.vertex Sstar r) := by
                simp_rw [lamStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                  Finset.sum_add_distrib, ← hVeq]
                congr 1
                · rw [Finset.mul_sum]; congr 1; ext r; ring
                · rw [Finset.mul_sum]; congr 1; ext r; ring
              rw [h1, (Finset.mem_filter.mp hi_in_F).2.2, (Finset.mem_filter.mp hSstar_F).2.2]
              ring
            -- Apply Lemma 2 Type II corollary
            apply lemma2_typeII_not_mem_stabUnion C hA hpos S c hsupp lamStar
              hlam_pos hlam_lt1 hlam_zero hface_eq j l
              (Finset.mem_of_mem_erase hj_er) (Finset.mem_of_mem_erase hl_er) hjl hsync _ hlam_mem
            intro w hw_nn hw_sum hw_out hw_fb
            -- Show w puts positive weight on {T ∈ F : j, l ∈ T} and on {T ∈ F : j, l ∉ T}
            refine ⟨?_, ?_⟩
            · by_contra hle; push_neg at hle
              have h0 : ∑ T ∈ F.filter (fun T => j ∈ T ∧ l ∈ T), w T = 0 :=
                le_antisymm hle (Finset.sum_nonneg fun T _ => hw_nn T)
              have hj0 : lamStar j = 0 := by
                rw [hw_fb j]
                apply Finset.sum_eq_zero; intro T _
                by_cases hTF : T ∈ F
                · by_cases hjT : j ∈ T
                  · have hlT : l ∈ T := (hsync T hTF).mp hjT
                    have hTmem : T ∈ F.filter (fun T => j ∈ T ∧ l ∈ T) :=
                      Finset.mem_filter.mpr ⟨hTF, hjT, hlT⟩
                    have hwT0 : w T = 0 := (Finset.sum_eq_zero_iff_of_nonneg
                      (fun X _ => hw_nn X)).mp h0 T hTmem
                    rw [hwT0, zero_mul]
                  · rw [← hVeq, MarginalProfile.vertex, P.zero_of_not_mem T j hjT, mul_zero]
                · rw [hw_out T hTF, zero_mul]
              linarith [hlam_pos j (Finset.mem_of_mem_erase hj_er)]
            · by_contra hle; push_neg at hle
              have h0 : ∑ T ∈ F.filter (fun T => j ∉ T ∧ l ∉ T), w T = 0 :=
                le_antisymm hle (Finset.sum_nonneg fun T _ => hw_nn T)
              have hwi0 : w {i} = 0 := by
                have hmem : ({i} : Finset (Fin N)) ∈ F.filter (fun T => j ∉ T ∧ l ∉ T) :=
                  Finset.mem_filter.mpr ⟨hi_in_F, by simp [Finset.ne_of_mem_erase hj_er],
                    by simp [Finset.ne_of_mem_erase hl_er]⟩
                exact (Finset.sum_eq_zero_iff_of_nonneg (fun X _ => hw_nn X)).mp h0 {i} hmem
              have hi_le : lamStar i ≤ P.q S i := by
                rw [hw_fb i]
                calc ∑ T : Finset (Fin N), w T * C.vertex T i
                    ≤ ∑ T : Finset (Fin N), w T * P.q S i := by
                      apply Finset.sum_le_sum; intro T _
                      by_cases hTF : T ∈ F
                      · rcases hF_sub T hTF with rfl | rfl | rfl
                        · rw [hwi0, zero_mul, zero_mul]
                        · rw [← hVeq, MarginalProfile.vertex,
                            P.zero_of_not_mem (S.erase i) i (Finset.notMem_erase i S), mul_zero]
                          exact mul_nonneg (hw_nn _) (le_of_lt (P.pos S i hiS))
                        · rw [← hVeq, MarginalProfile.vertex]
                      · rw [hw_out T hTF, zero_mul, zero_mul]
                  _ = (∑ T : Finset (Fin N), w T) * P.q S i := by rw [← Finset.sum_mul]
                  _ = P.q S i := by rw [hw_sum, one_mul]
              linarith
          -- Combine ¬Case 1 and ¬Case 2: L_i(v(S)) = 1 and L_i(v(S.erase i)) ≤ 1!
          have hle_max : max (P.L i (P.vertex S)) (P.L i (P.vertex (S.erase i))) ≤ 1 :=
            le_of_not_gt hnot_case2
          have h1 : P.L i (P.vertex S) ≤ 1 := le_trans (le_max_left _ _) hle_max
          have h2 : P.L i (P.vertex (S.erase i)) ≤ 1 := le_trans (le_max_right _ _) hle_max
          have h3 : P.L i (P.vertex S) = 1 := by
            by_contra hne
            exact hnot_case1 ⟨lt_of_le_of_ne h1 hne, h2⟩
          exact ⟨h3, h2⟩
  -- Deduce CondA and CondB from hind
  refine ⟨?_, ?_⟩
  · intro S i hiS
    exact (hind S.card (Finset.one_le_card.mpr ⟨i, hiS⟩) S rfl i hiS).1
  · intro S i hiS
    let S' := insert i S
    have hres := (hind S'.card (Finset.one_le_card.mpr ⟨i, Finset.mem_insert_self i S⟩)
      S' rfl i (Finset.mem_insert_self i S)).2
    rwa [Finset.erase_insert hiS] at hres

/-- Sufficiency `(5) → (4)` of Theorem 4: under **(A)** and **(B)**, persistent ALOHA
    achieves the entire capacity region `S_ALOHA(1) = C` (for EVERY joint law matching
    the marginals). -/
theorem theorem4_sufficiency {N : ℕ} [NeZero N] (C : MprChannel N)
    (hA : AlohaStabilityInput) (hDai : DaiFluidStabilityInput hA)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hCondA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hCondB : (MarginalProfile.ofChannel C hpos hmono).CondB) :
    hA.stabFixed C (fun _ => 1) = C.capacityRegion := by
  let P := MarginalProfile.ofChannel C hpos hmono
  have hCeq : C.capacityRegion = P.polytope Finset.univ := by
    have h1 : C.capacityRegion = P.subCapacityRegion Finset.univ := by
      unfold MprChannel.capacityRegion MarginalProfile.subCapacityRegion
      congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
    rw [h1, P.lemma3_polytope_identity hCondA hCondB Finset.univ]
  apply Set.Subset.antisymm
  · calc hA.stabFixed C (fun _ => 1)
        ⊆ hA.stabUnion C := by
          rw [hA.stabUnion_eq C]
          exact subset_closure.trans' (Set.subset_biUnion_of_mem (u := fun p => hA.stabFixed C p)
            (fun _ => ⟨by norm_num, le_rfl⟩))
      _ ⊆ C.capacityRegion := hA.stabUnion_subset_capacity C
  · -- Show every x ∈ P.polytope Finset.univ is a limit of strictly interior points in stabFixed C 1
    rw [hCeq]
    intro x hx
    -- Use x_n = (1 - 1/(n+2)) • x + (1/(2(n+2))) • v_small, where v_small > 0 has V(v_small) ≤ 1
    -- Even simpler: let u_i = 1 / (N * ∑_j a_{ij}) > 0, or just u_i = (1 / (N * max_j a_{ji} + 1)) > 0!
    -- Even simpler: u = (1 / (N : ℝ)) • ∑_j v({j}) has u_i > 0 and L_k(u) ≤ 1 for all k!
    let u : Fin N → ℝ := fun i => (1 / (N : ℝ)) * P.q {i} i
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hu_pos : ∀ i, 0 < u i := fun i =>
      mul_pos (one_div_pos.mpr hNpos) (P.pos {i} i (Finset.mem_singleton_self i))
    have hu_le1 : ∀ k : Fin N, P.L k u ≤ 1 := by
      intro k
      have h1 : P.L k u = (1 / (N : ℝ)) * ∑ j : Fin N, P.L k (P.vertex {j}) := by
        conv_lhs => unfold MarginalProfile.L
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [P.L_vertex, Finset.sum_singleton]
        dsimp only [u]; ring
      rw [h1]
      have hsum : ∑ j : Fin N, P.L k (P.vertex {j}) ≤ (N : ℝ) := by
        calc ∑ j : Fin N, P.L k (P.vertex {j})
            ≤ ∑ _j : Fin N, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro j _
              by_cases hkj : k = j
              · subst hkj; exact le_of_eq (P.L_singleton_self k)
              · exact hCondB {j} k (by simp [hkj])
          _ = (N : ℝ) := by simp
      calc (1 / (N : ℝ)) * ∑ j : Fin N, P.L k (P.vertex {j})
          ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hNpos)
    let xSeq : ℕ → Fin N → ℝ := fun n =>
      (1 - 2 / ((n : ℝ) + 4)) • x + (1 / ((n : ℝ) + 4)) • u
    have hxSeq_mem : ∀ n, xSeq n ∈ hA.stabFixed C (fun _ => 1) := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hpos_n : ∀ i, 0 < xSeq n i := by
        intro i
        simp only [xSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ (1 - 2 / ((n : ℝ) + 4)) * x i :=
          mul_nonneg (by rw [sub_nonneg, div_le_one hden]; linarith) (hx.1 i)
        have h2 : 0 < (1 / ((n : ℝ) + 4)) * u i := mul_pos (one_div_pos.mpr hden) (hu_pos i)
        linarith
      have hV_lt1 : P.lyapV (xSeq n) < 1 := by
        unfold MarginalProfile.lyapV
        rw [Finset.sup'_lt_iff]
        intro k _
        have hLk : P.L k (xSeq n) =
            (1 - 2 / ((n : ℝ) + 4)) * P.L k x + (1 / ((n : ℝ) + 4)) * P.L k u := by
          unfold MarginalProfile.L xSeq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; congr 1; ext j; ring
          · rw [Finset.mul_sum]; congr 1; ext j; ring
        rw [hLk]
        have h1 : P.L k x ≤ 1 := hx.2.2 k (Finset.mem_univ k)
        have h2 : P.L k u ≤ 1 := hu_le1 k
        have h3 : 0 ≤ 1 - 2 / ((n : ℝ) + 4) := by rw [sub_nonneg, div_le_one hden]; linarith
        have h4 : 0 < 1 / ((n : ℝ) + 4) := one_div_pos.mpr hden
        have h5 : (1 - 2 / ((n : ℝ) + 4)) * 1 + (1 / ((n : ℝ) + 4)) * 1 =
            1 - 1 / ((n : ℝ) + 4) := by ring
        nlinarith
      have hdelta : 0 < 1 - P.lyapV (xSeq n) := sub_pos.mpr hV_lt1
      apply hDai.fluid_stable C hpos hmono (xSeq n) (2 / (1 - P.lyapV (xSeq n)))
        (div_pos (by norm_num) hdelta) hpos_n
      intro fl hinit
      exact fluid_lyap_drains P hCondA hCondB (xSeq n) hdelta fl hinit
    have htend : Tendsto xSeq atTop (nhds x) := by
      have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hzero2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => (1 - 2 / ((n : ℝ) + 4)) • x) atTop (nhds ((1 - (0 : ℝ)) • x)) :=
        (tendsto_const_nhds.sub hzero2).smul_const x
      have h2 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 4)) • u) atTop (nhds ((0 : ℝ) • u)) :=
        hzero.smul_const u
      simpa [xSeq] using h1.add h2
    exact (hA.isClosed_stabFixed C (fun _ => 1)).mem_of_tendsto htend (Eventually.of_forall hxSeq_mem)

/-- **Theorem 4 (Complete Characterization of Asymmetric `N ≥ 2` MAC-Optimality, `thm:nec-suff`):**
    All five conditions are equivalent, and whenever they hold `C = {λ ≥ 0 : L_i(λ) ≤ 1 ∀ i}`. -/
theorem theorem4_mac_optimality {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (hA : AlohaStabilityInput) (hDai : DaiFluidStabilityInput hA)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone) :
    let P := MarginalProfile.ofChannel C hpos hmono
    (Convex ℝ (hA.stabUnion C) ↔ IsPolyhedron (hA.stabUnion C)) ∧
    (IsPolyhedron (hA.stabUnion C) ↔ hA.stabUnion C = C.capacityRegion) ∧
    (hA.stabUnion C = C.capacityRegion ↔ hA.stabFixed C (fun _ => 1) = C.capacityRegion) ∧
    (hA.stabFixed C (fun _ => 1) = C.capacityRegion ↔ P.CondA ∧ P.CondB) ∧
    ((P.CondA ∧ P.CondB) → C.capacityRegion = P.polytope Finset.univ) := by
  haveI : NeZero N := ⟨by omega⟩
  intro P
  have h1_3 : Convex ℝ (hA.stabUnion C) ↔ hA.stabUnion C = C.capacityRegion :=
    (theorem3_part1_conv_eq_capacity C hA hmono).2.1
  have h2_1 : IsPolyhedron (hA.stabUnion C) → Convex ℝ (hA.stabUnion C) := isPolyhedron_convex
  have h3_5 : hA.stabUnion C = C.capacityRegion → P.CondA ∧ P.CondB :=
    theorem4_necessity hN C hA hpos hmono
  have h5_4 : P.CondA ∧ P.CondB → hA.stabFixed C (fun _ => 1) = C.capacityRegion :=
    fun ⟨h1, h2⟩ => theorem4_sufficiency C hA hDai hpos hmono h1 h2
  have h4_3 : hA.stabFixed C (fun _ => 1) = C.capacityRegion → hA.stabUnion C = C.capacityRegion := by
    intro h4
    apply Set.Subset.antisymm (hA.stabUnion_subset_capacity C)
    rw [← h4, hA.stabUnion_eq C]
    exact subset_closure.trans' (Set.subset_biUnion_of_mem (u := fun p => hA.stabFixed C p)
      (fun _ => ⟨by norm_num, le_rfl⟩))
  have h5_Ceq : P.CondA ∧ P.CondB → C.capacityRegion = P.polytope Finset.univ := by
    rintro ⟨h1, h2⟩
    have hsub : C.capacityRegion = P.subCapacityRegion Finset.univ := by
      unfold MprChannel.capacityRegion MarginalProfile.subCapacityRegion
      congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
      · rintro ⟨S, rfl⟩; exact ⟨S, by ext i; simp [P, MarginalProfile.ofChannel,
          MarginalProfile.vertex, C.vertex_eq_marginal]⟩
    rw [hsub, P.lemma3_polytope_identity h1 h2 Finset.univ]
  have h5_2 : P.CondA ∧ P.CondB → IsPolyhedron (hA.stabUnion C) := by
    intro h5
    rw [h4_3 (h5_4 h5), h5_Ceq h5]
    exact P.isPolyhedron_polytope_univ
  exact ⟨⟨fun h1 => h5_2 (h3_5 (h1_3.mp h1)), h2_1⟩,
    ⟨fun h2 => h1_3.mp (h2_1 h2), fun h3 => h5_2 (h3_5 h3)⟩,
    ⟨fun h3 => h5_4 (h3_5 h3), h4_3⟩,
    ⟨fun h4 => h3_5 (h4_3 h4), h5_4⟩,
    h5_Ceq⟩

/-- Coplanarity and non-violation suffice for every reception law with the same marginals. -/
theorem theorem4_all_matching_joint_laws {N : ℕ} [NeZero N] (C C' : MprChannel N)
    (hA : AlohaStabilityInput) (hDai : DaiFluidStabilityInput hA)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (hCondA : (MarginalProfile.ofChannel C hpos hmono).CondA)
    (hCondB : (MarginalProfile.ofChannel C hpos hmono).CondB)
    (hmatch : ∀ S i, C'.marginal S i = C.marginal S i) :
    hA.stabFixed C' (fun _ => 1) = C.capacityRegion := by
  have hpos' : C'.StrictlyPositiveMarginals := by
    intro S i hi
    rw [hmatch]
    exact hpos S i hi
  have hmono' : C'.InterferenceMonotone := by
    intro S S' hSS' i hi
    rw [hmatch, hmatch]
    exact hmono hSS' i hi
  have hprofiles : MarginalProfile.ofChannel C' hpos' hmono' =
      MarginalProfile.ofChannel C hpos hmono := by
    unfold MarginalProfile.ofChannel
    congr 1
    exact funext fun S => funext (hmatch S)
  have hvertices : C'.vertex = C.vertex := by
    funext S i
    simp only [MprChannel.vertex_eq_marginal, hmatch]
  have hcapacity : C'.capacityRegion = C.capacityRegion := by
    simp only [MprChannel.capacityRegion, hvertices]
  rw [← hcapacity]
  exact theorem4_sufficiency C' hA hDai hpos' hmono'
    (hprofiles.symm ▸ hCondA) (hprofiles.symm ▸ hCondB)

open Lean Elab Command in
run_cmd do
  for declaration in #[
      ``MarginalProfile.lemma3_polytope_identity,
      ``MarginalProfile.lemma3_miracle_inequality,
      ``fluid_lyap_drains,
      ``theorem4_necessity,
      ``theorem4_sufficiency,
      ``theorem4_mac_optimality,
      ``theorem4_all_matching_joint_laws] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
