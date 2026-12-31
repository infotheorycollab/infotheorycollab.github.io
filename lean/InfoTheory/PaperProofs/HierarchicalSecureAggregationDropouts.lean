import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Unimodular
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.EntropyCalculus
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Model
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Preliminaries
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.CommAndAchiev
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.ClusterMI
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.UnimodularXY
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Switching
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.SeparationAndV01
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Achievability
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.LinearExact

/-!
# Hierarchical Secure Aggregation With Dropouts: Entry Module

This module imports all 11 support modules for the manuscript
*Hierarchical Secure Aggregation With Dropouts: Communication–Key Tradeoffs
and Exact Rate Regimes*, supplies the matching achievability corollaries for
Proposition 1 and Theorems 6–8, and verifies via a `run_cmd` guard that every
exported theorem in `InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts`
depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Proposition 1** (`prop:feasibility`): `Scheme.prop_feasibility` (`Preliminaries`)
  and `prop_feasibility_achiev` (below).
- **Lemma 1** (`lem:round1-basics`): `Scheme.lem_round1_local_sum_inj`,
  `Scheme.lem_round1_single_user_inj`, `Scheme.lem_round1_rates_ge_one`,
  `Scheme.lem_round1_server_privacy`, `Scheme.lem_round1_residual_uncertainty`,
  and `Scheme.lem_round1_UL_bounds` (`Preliminaries`).
- **Theorem 1** (`thm:comm-achiev`): `thm_comm_achiev_part1` and
  `comm_polyhedron_extreme_points` (`CommAndAchiev`), together with
  `exists_vertex_scheme` and `thm_comm_achiev_part2` (`Achievability`).
- **Theorem 2** (`thm:cluster-mi`): `thm_cluster_mi_part1`, `thm_cluster_mi_part2`,
  `thm_cluster_mi_part3_real_cl`, `thm_cluster_mi_part3_R_star` (`ClusterMI`),
  together with exact realized-excess achievability `thm_cluster_mi_part3_achiev_b0`
  and `thm_cluster_mi_part3_achiev_pareto` (`Achievability`).
- **Lemma 2** (`lem:unimod-matrix`): `lem_unimod_matrix` (`Unimodular`).
- **Theorem 3** (`thm:unimodular-xy`): `thm_unimodular_xy_part1`, `pareto_B_r_xy`,
  `thm_unimodular_xy_part2_han`, and `thm_unimodular_xy_part3` (including full Round-1
  and Round-2 relay/server privacy verification) (`UnimodularXY`).
- **Lemma 3** (`lem:det`): `lem_det` (`Switching`).
- **Theorem 4** (`thm:switching`): `thm_switching_part1`, `thm_switching_pareto`,
  and `thm_switching_v01` (`Switching`).
- **Theorem 5** (`thm:separation`): `tauR_eq_T_iff`, `thm_separation_part1`,
  `thm_separation_part2`, and `thm_separation_part3` (`SeparationAndV01`).
- **Theorem 6** (`thm:v01-exact`): `thm_v01_exact_part1`, `thm_v01_exact_part2`,
  `thm_v01_exact_part3` (`SeparationAndV01`), together with
  `thm_v01_exact_part1_achiev` and `thm_v01_exact_part2_achiev` (below).
- **Theorem 7** (`thm:linear-t1`): `IsKeyLinearScheme`, `thm_linear_t1_converse`,
  and `IsKeyLinearScheme.thm_linear_t1_scheme` (`LinearExact`), together with
  `thm_linear_t1_achiev` and `thm_linear_t1_achiev_large_field` (below).
- **Theorem 8** (`thm:fd-v01`): `IsKeyLinearScheme`, `thm_fd_v01_converse`,
  and `IsKeyLinearScheme.thm_fd_v01_scheme` (`LinearExact`), together with
  `thm_fd_v01_achiev` and `thm_fd_v01_achiev_large_field` (below).
-/

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

private lemma vec6_eq {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄) (h5 : a₅ = b₅) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℝ) = ![b₀, b₁, b₂, b₃, b₄, b₅] := by
  subst h0 h1 h2 h3 h4 h5; rfl

/-- **Proposition 1 (`prop:feasibility`, sufficiency)**:
    Whenever `Admissible U U₀ V V₀ T` holds (`2 ≤ U₀ < U`, `1 ≤ V₀ < V`,
    `T < (U₀ - 1) * V₀`), `R_star U U₀ V V₀ T` is nonempty. -/
theorem prop_feasibility_achiev {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T) :
    (R_star U U₀ V V₀ T).Nonempty :=
  ⟨_, (thm_comm_achiev_part2 hadm).1 0 (Or.inl rfl)⟩

/-- **Theorem 6, Part 1 (`thm:v01-exact`, achievability)**:
    For `U₀ = 2, V₀ = 1, T = 0` and `V < U`, the corner point
    `(1, 1, 1/2, 1/2, (U + 1)/2, U)` lies in `R_star U 2 V 1 0`. -/
theorem thm_v01_exact_part1_achiev {U V : ℕ} (hadm : Admissible U 2 V 1 0) (hVU : V < U) :
    (![1, 1, (1 : ℝ) / 2, (1 : ℝ) / 2, ((U : ℝ) + 1) / 2, (U : ℝ)] : Fin 6 → ℝ) ∈
      R_star U 2 V 1 0 := by
  have hach := (thm_comm_achiev_part2 hadm).1 0 (Or.inl rfl)
  have hU1 : 1 ≤ U := by have := hadm.1; have := hadm.2.1; omega
  have hL0 : LVertex 2 1 0 0 = 2 := by unfold LVertex mVertex sVertex aParam rParam; simp
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 0 = U := by unfold pParam; omega
  rw [hL0, hm0, hp0] at hach
  refine Set.mem_of_eq_of_mem ?_ hach
  refine vec6_eq rfl rfl (by norm_num) (by norm_num) ?_ ?_
  · simp only [↓reduceIte]; rw [Nat.cast_sub hU1]; push_cast; ring
  · have hVU' : (V : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hVU
    have hmin : min (1 : ℝ) 2 = 1 := min_eq_left (by norm_num)
    push_cast; rw [hmin, max_eq_left] <;> linarith

/-- **Theorem 6, Part 2 (`thm:v01-exact`, achievability)**:
    For `V₀ = 1, T = 0` and `V < U`, the communication-optimal point
    `(1, 1, 1/U₀, 1/U₀, 1 + (U - 1)/U₀, U)` lies in `R_star U U₀ V 1 0`. -/
theorem thm_v01_exact_part2_achiev {U U₀ V : ℕ} (hadm : Admissible U U₀ V 1 0) (hVU : V < U) :
    (![1, 1, 1 / (U₀ : ℝ), 1 / (U₀ : ℝ),
      1 + ((U - 1 : ℕ) : ℝ) / (U₀ : ℝ), (U : ℝ)] : Fin 6 → ℝ) ∈ R_star U U₀ V 1 0 := by
  have hach := (thm_comm_achiev_part2 hadm).1 0 (Or.inl rfl)
  have hU0 : 2 ≤ U₀ := hadm.1
  have hL0 : LVertex U₀ 1 0 0 = U₀ := by unfold LVertex mVertex sVertex aParam rParam; simp
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 0 = U := by unfold pParam; omega
  rw [hL0, hm0, hp0] at hach
  refine Set.mem_of_eq_of_mem ?_ hach
  refine vec6_eq rfl rfl rfl (by simp) (by simp) ?_
  have hVU' : (V : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hVU
  have hU0' : (2 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU0
  have hmin : min (1 : ℝ) (U₀ : ℝ) = 1 := min_eq_left (by linarith)
  have hU0ne : (U₀ : ℝ) ≠ 0 := by linarith
  push_cast; rw [hmin, max_eq_left]
  · field_simp [hU0ne]; ring
  · nlinarith

/-- **Theorem 7 (`thm:linear-t1`, achievability at vertex `b = 0`)**:
    For `V₀ = 1, T = 1`, `U₀ ≥ 3`, and `V < U`, the vertex `b = 0` rate tuple
    `(1, 1, 1/(U₀ - 1), 1/(U₀ - 1), 1 + (U + 1)/(U₀ - 1), U + 1 + (U + 1)/(U₀ - 1))`
    lies in `R_star U U₀ V 1 1` (matching `thm_linear_t1_converse`). -/
theorem thm_linear_t1_achiev {U U₀ V : ℕ} (hadm : Admissible U U₀ V 1 1) (hVU : V < U) :
    (![1, 1, 1 / ((U₀ - 1 : ℕ) : ℝ), 1 / ((U₀ - 1 : ℕ) : ℝ),
      1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ),
      (U : ℝ) + 1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ)] : Fin 6 → ℝ) ∈
      R_star U U₀ V 1 1 := by
  have hach := (thm_comm_achiev_part2 hadm).1 0 (Or.inl rfl)
  have hU0 : 3 ≤ U₀ := by have := hadm.2.2.2.2; omega
  have hL0 : LVertex U₀ 1 1 0 = U₀ - 1 := by unfold LVertex mVertex sVertex aParam rParam; simp [mVertex]
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 1 = U + 1 := by unfold pParam; omega
  rw [hL0, hm0, hp0] at hach
  refine Set.mem_of_eq_of_mem ?_ hach
  refine vec6_eq rfl rfl rfl (by simp) (by simp) ?_
  have hVU' : (V : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hVU
  have hLpos : (2 : ℝ) ≤ ((U₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ U₀ - 1 by omega)
  have hmin : min (1 : ℝ) ((U₀ - 1 : ℕ) : ℝ) = 1 := min_eq_left (by linarith)
  have hLne : ((U₀ - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  push_cast; rw [hmin, max_eq_left]
  · field_simp [hLne]; ring
  · nlinarith

/-- **Theorem 7 (`thm:linear-t1`, large-field achievability at vertex `b = 0`)**:
    For `V₀ = 1, T = 1`, `U₀ ≥ 3`, and `V < U`, there exists `Q` such that over every
    finite field `Fq` with `Q ≤ |Fq|`, there is a valid scheme `S` of blocklength
    `L = U₀ - 1` achieving `(1, 1, 1/(U₀ - 1), 1/(U₀ - 1), 1 + (U + 1)/(U₀ - 1), U + 1 + (U + 1)/(U₀ - 1))`. -/
theorem thm_linear_t1_achiev_large_field {U U₀ V : ℕ} (hadm : Admissible U U₀ V 1 1) (hVU : V < U) :
    ∃ Q : ℕ, ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Q ≤ Fintype.card Fq →
      ∃ S : Scheme U U₀ V 1 1, S.IsValid ∧ Nonempty (S.Fq ≃+* Fq) ∧
        S.L = U₀ - 1 ∧
        S.R_X1 = 1 ∧ S.R_Y1 = 1 ∧
        S.xRate = 1 / ((U₀ - 1 : ℕ) : ℝ) ∧
        S.yRate = 1 / ((U₀ - 1 : ℕ) : ℝ) ∧
        S.R_Z = 1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ) ∧
        S.R_Sigma = (U : ℝ) + 1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ) := by
  have hU0 : 3 ≤ U₀ := by have := hadm.2.2.2.2; omega
  have hL0 : LVertex U₀ 1 1 0 = U₀ - 1 := by unfold LVertex mVertex sVertex aParam rParam; simp [mVertex]
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 1 = U + 1 := by unfold pParam; omega
  obtain ⟨Q, hQ⟩ := exists_vertex_scheme hadm (Or.inl rfl)
  refine ⟨Q, fun Fq _ _ _ hcard => ?_⟩
  obtain ⟨S, hval, heFq, hSL, hRX1, hRY1, hxR, hyR, _, hRS, hRZ_eq⟩ := hQ Fq hcard
  have hRZ := (hRZ_eq (le_refl 1)).1
  refine ⟨S, hval, heFq, hSL.trans hL0, hRX1, hRY1, ?_, ?_, ?_, ?_⟩
  · rw [hxR, hL0]
  · rw [hyR, hL0, hm0]; simp
  · rw [hRZ, hL0, hp0]
  · rw [hRS, hL0, hp0]
    have hVU' : (V : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hVU
    have hLpos : (2 : ℝ) ≤ ((U₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ U₀ - 1 by omega)
    have hmin : min (1 : ℕ) (U₀ - 1) = 1 := Nat.min_eq_left (by omega)
    rw [hmin]
    have hLne : ((U₀ - 1 : ℕ) : ℝ) ≠ 0 := by linarith
    push_cast
    rw [max_eq_left (by nlinarith)]
    field_simp [hLne]; ring

/-- **Theorem 8 (`thm:fd-v01`, achievability at vertex `b = 0`, Eq. 38)**:
    For `U₀ = 2, V₀ = 1, T = 0` and `U - 1 ≤ V`, the vertex `b = 0` rate tuple
    `(1, 1, 1/2, 1/2, 1 + V/2, max(U, V + 1/2))` lies in `R_star U 2 V 1 0`
    (matching `thm_fd_v01_scheme` for all `V ≥ U - 1`). -/
theorem thm_fd_v01_achiev {U V : ℕ} (hadm : Admissible U 2 V 1 0) (hUV : U - 1 ≤ V) :
    (![1, 1, (1 : ℝ) / 2, (1 : ℝ) / 2, 1 + (V : ℝ) / 2,
      max (U : ℝ) ((V : ℝ) + 1 / 2)] : Fin 6 → ℝ) ∈ R_star U 2 V 1 0 := by
  have hach := (thm_comm_achiev_part2 hadm).1 0 (Or.inl rfl)
  have hL0 : LVertex 2 1 0 0 = 2 := by unfold LVertex mVertex sVertex aParam rParam; simp
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 0 = V + 1 := by unfold pParam; omega
  rw [hL0, hm0, hp0] at hach
  refine Set.mem_of_eq_of_mem ?_ hach
  refine vec6_eq rfl rfl (by norm_num) (by norm_num) ?_ ?_
  · simp only [↓reduceIte, Nat.add_sub_cancel]; norm_num
  · have hmin : min (1 : ℝ) 2 = 1 := min_eq_left (by norm_num)
    push_cast; rw [hmin]
    by_cases hcmp : (U : ℝ) * 2 ≥ (V : ℝ) * 2 + 1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · push Not at hcmp
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- **Theorem 8 (`thm:fd-v01`, large-field achievability at vertex `b = 0`, Eq. 38)**:
    For `U₀ = 2, V₀ = 1, T = 0` and `U - 1 ≤ V`, there exists `Q` such that over every
    finite field `Fq` with `Q ≤ |Fq|`, there is a valid scheme `S` of blocklength `L = 2`
    achieving `(1, 1, 1/2, 1/2)`, `R_Z ≤ 1 + V/2`, and `R_Σ = max(U, V + 1/2)`. -/
theorem thm_fd_v01_achiev_large_field {U V : ℕ} (hadm : Admissible U 2 V 1 0) (hUV : U - 1 ≤ V) :
    ∃ Q : ℕ, ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Q ≤ Fintype.card Fq →
      ∃ S : Scheme U 2 V 1 0, S.IsValid ∧ Nonempty (S.Fq ≃+* Fq) ∧
        S.L = 2 ∧
        S.R_X1 = 1 ∧ S.R_Y1 = 1 ∧
        S.xRate = (1 : ℝ) / 2 ∧
        S.yRate = (1 : ℝ) / 2 ∧
        S.R_Z ≤ 1 + (V : ℝ) / 2 ∧
        S.R_Sigma = max (U : ℝ) ((V : ℝ) + 1 / 2) := by
  have hL0 : LVertex 2 1 0 0 = 2 := by unfold LVertex mVertex sVertex aParam rParam; simp
  have hm0 : mVertex 1 0 = 1 := by unfold mVertex; simp
  have hp0 : pParam U V 0 = V + 1 := by unfold pParam; omega
  obtain ⟨Q, hQ⟩ := exists_vertex_scheme hadm (Or.inl rfl)
  refine ⟨Q, fun Fq _ _ _ hcard => ?_⟩
  obtain ⟨S, hval, heFq, hSL, hRX1, hRY1, hxR, hyR, hRZ_le, hRS, _⟩ := hQ Fq hcard
  refine ⟨S, hval, heFq, hSL.trans hL0, hRX1, hRY1, ?_, ?_, ?_, ?_⟩
  · rw [hxR, hL0]; norm_num
  · rw [hyR, hL0, hm0]; norm_num
  · rw [hL0, hp0] at hRZ_le; simpa only [↓reduceIte, Nat.add_sub_cancel, Nat.cast_ofNat] using hRZ_le
  · rw [hRS, hL0, hp0]
    have hmin : min (1 : ℕ) 2 = 1 := by decide
    rw [hmin]; push_cast
    by_cases hcmp : (U : ℝ) * 2 ≥ (V : ℝ) * 2 + 1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · push Not at hcmp
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-! ### Standard-Axiom Guard (`propext`, `Classical.choice`, `Quot.sound`) -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
