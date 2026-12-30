import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Segre
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.ChainAndVosper

/-!
# Theorem 4 and Corollary 1: the general-partition lower bound `K* ≥ p₁p₂ + p₂p₃`

Cited inputs (see `CitedInputs.lean`), both over `AlgebraicClosure F`:
* `SegreLinearSectionComponents` (degree of the Segre variety + refined Bézout), used through
  Theorem 2(b) (`Segre.lean`);
* `LinearVosperBSZ` (linear Vosper theorem of Bachoc–Serra–Zémor, Thm. 33).

Main results: `theorem_4_no_scheme`, `theorem_4_optThresholdFinite_ge`,
`theorem_4_optThreshold_ge`, `cor_1a_232`, `cor_1b_2p22_lb`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Module MvPolynomial

section Theorem4AndCorollary1

/-- Conclusion of **Theorem 2(b)** in basis form (proved from the Segre component bound in
`functionFieldReduction_of_segre`): every `N`-worker scheme of threshold `K₀` over `K` yields a
field `L ⊇ K`, subspaces `V₁, V₂ ≤ L` with bases indexed by the blocks, `dim(V₁V₂) ≤ K₀`, and
functionals realising every target tensor `T_{uw}` through the multiplication map. -/
def FunctionFieldReduction.{u} (K : Type u) [Field K] [IsAlgClosed K]
    (p1 p2 p3 N K0 : ℕ) : Prop :=
  ∀ S : LinearCodedScheme K p1 p2 p3 N,
    S.HasRecoveryThreshold K0 →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (V1 V2 : Submodule K L) (_ : Module.Finite K V1) (_ : Module.Finite K V2)
      (f : Module.Basis (Fin p1 × Fin p2) K V1)
      (g : Module.Basis (Fin p2 × Fin p3) K V2),
      Module.finrank K ↥(V1 * V2) ≤ K0 ∧
      ∀ (u : Fin p1) (w : Fin p3),
        ∃ ψ : ↥(V1 * V2) →ₗ[K] K,
          ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
            ψ ⟨(f (u', v) : L) * (g (v', w') : L),
               Submodule.mul_mem_mul (f (u', v)).2 (g (v', w')).2⟩ =
              if u = u' ∧ v = v' ∧ w = w' then 1 else 0

/-- **Lemma 3(b)** in chain form (proved from the cited `LinearVosperBSZ` in
`linearVosperAllChar_of_BSZ`). -/
def LinearVosperAllChar.{u} (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L]
    (V1 V2 : Submodule K L) [Module.Finite K V1] [Module.Finite K V2],
    2 ≤ Module.finrank K V1 → 2 ≤ Module.finrank K V2 →
    Module.finrank K ↥(V1 * V2) = Module.finrank K V1 + Module.finrank K V2 - 1 →
    ∃ (a b t : L), a ≠ 0 ∧ b ≠ 0 ∧ t ∉ Set.range (algebraMap K L) ∧
      V1 = polyChain K a t (Module.finrank K V1) ∧
      V2 = polyChain K b t (Module.finrank K V2)

/-- **Theorem 4 (General-Partition Lower Bound, fixed `N`):**
(reduction form) Given the conclusion of Theorem 2(b) and Lemma 3(b) over `AlgebraicClosure F`,
no `N`-worker scheme achieves threshold `K0 ≤ m + n - 1`. -/
theorem theorem_4_no_scheme_of_reduction {F : Type*} [Field F]
    {p1 p2 p3 N K0 : ℕ} (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 2 ≤ p3)
    (hK0 : K0 ≤ p1 * p2 + p2 * p3 - 1)
    (hFFR : FunctionFieldReduction (AlgebraicClosure F) p1 p2 p3 N K0)
    (hVosper : LinearVosperAllChar (AlgebraicClosure F))
    (S : LinearCodedScheme F p1 p2 p3 N)
    (hS : S.HasRecoveryThreshold K0) : False := by
  let K := AlgebraicClosure F
  let S_K := S.mapRingHom (algebraMap F K)
  have hS_K : S_K.HasRecoveryThreshold K0 := hS.mapRingHom (algebraMap F K)
  obtain ⟨L, _, _, V1, V2, _, _, f, g, hdim_le, hW⟩ := hFFR S_K hS_K
  have hdim1 : Module.finrank K V1 = p1 * p2 := by
    rw [Module.finrank_eq_card_basis f, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdim2 : Module.finrank K V2 = p2 * p3 := by
    rw [Module.finrank_eq_card_basis g, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h1_ge2 : 2 ≤ Module.finrank K V1 := by rw [hdim1]; nlinarith
  have h2_ge2 : 2 ≤ Module.finrank K V2 := by rw [hdim2]; nlinarith
  have hCD := lemma_3a_linear_cauchy_davenport V1 V2 (le_trans (by decide : 1 ≤ 2) h1_ge2)
    (le_trans (by decide : 1 ≤ 2) h2_ge2)
  have hdim_eq : Module.finrank K ↥(V1 * V2) = Module.finrank K V1 + Module.finrank K V2 - 1 := by
    change Module.finrank K ↥(V1 * V2) ≤ K0 at hdim_le
    change Module.finrank K V1 + Module.finrank K V2 - 1 ≤ Module.finrank K ↥(V1 * V2) at hCD
    omega
  obtain ⟨a, b, t, ha0, hb0, htK, hV1_eq, hV2_eq⟩ := hVosper L V1 V2 h1_ge2 h2_ge2 hdim_eq
  -- Set `c := a * b⁻¹ ≠ 0`: then `dim(V1 ⊓ c V2) = min(p1 * p2, p2 * p3)`.
  let c : L := a * b⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
  have hV2_eq' : V2 = polyChain K b t (p2 * p3) := by rwa [hdim2] at hV2_eq
  have hcV2 : V2.map (mulLeftF (F := K) c) = polyChain K a t (p2 * p3) := by
    rw [hV2_eq']
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, polyChain, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have hmul : mulLeftF (F := K) c (t ^ j.1 * b) = t ^ j.1 * a := by
        change c * (t ^ j.1 * b) = t ^ j.1 * a
        dsimp only [c]; rw [mul_comm (t ^ j.1) b, ← mul_assoc, inv_mul_cancel_right₀ hb0, mul_comm]
      rw [hmul]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [polyChain, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨t ^ j.1 * b, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
      change c * (t ^ j.1 * b) = t ^ j.1 * a
      dsimp only [c]; rw [mul_comm (t ^ j.1) b, ← mul_assoc, inv_mul_cancel_right₀ hb0, mul_comm]
  have hmin_le : polyChain K a t (min (p1 * p2) (p2 * p3)) ≤ V1 ⊓ V2.map (mulLeftF (F := K) c) := by
    rw [hV1_eq, hcV2, hdim1]
    refine le_inf ?_ ?_
    · rw [polyChain, Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, lt_of_lt_of_le hj (min_le_left _ _)⟩, rfl⟩
    · rw [polyChain, Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, lt_of_lt_of_le hj (min_le_right _ _)⟩, rfl⟩
  haveI : Module.Finite K ↥(V1 ⊓ V2.map (mulLeftF (F := K) c)) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : V1 ⊓ _ ≤ V1))
      (Submodule.inclusion_injective _)
  have hdim_ge : min (p1 * p2) (p2 * p3) ≤ Module.finrank K ↥(V1 ⊓ V2.map (mulLeftF (F := K) c)) := by
    have := Submodule.finrank_mono hmin_le
    rwa [finrank_polyChain ha0 htK] at this
  have hstrict := prop_1_sym_block_strict hp1 hp2 hp3 V1 V2 f g hW c hc0
  change Module.finrank K ↥(V1 ⊓ V2.map (mulLeftF (F := K) c)) < min (p1 * p2) (p2 * p3) at hstrict
  omega


/-- Theorem 2(b) yields the basis form `FunctionFieldReduction`. -/
theorem functionFieldReduction_of_segre {K : Type*} [Field K] [IsAlgClosed K]
    (hB : SegreLinearSectionComponents K) {p1 p2 p3 N K0 : ℕ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (hN : (K0 - 1) * segreDegree (p1 * p2) (p2 * p3) + 1 ≤ N) :
    FunctionFieldReduction K p1 p2 p3 N K0 := by
  intro S hS
  obtain ⟨Z, -, -, -, hdim, L, _, _, ev, -, h1, h2, h3, h4⟩ :=
    theorem_2b_function_field_reduction hB hp1 hp2 hp3 S hS hN
  refine ⟨L, inferInstance, inferInstance, _, _,
    Module.Finite.span_of_finite K (Set.finite_range _),
    Module.Finite.span_of_finite K (Set.finite_range _),
    Basis.span h1, Basis.span h2, h3.le.trans hdim, fun u w => ?_⟩
  obtain ⟨ψ, hψ⟩ := h4 u w
  refine ⟨ψ, fun u' v v' w' => ?_⟩
  rw [← hψ u' v v' w']
  congr 2
  simp only [Basis.span_apply]

/-- The cited linear Vosper theorem in chain form. -/
theorem linearVosperAllChar_of_BSZ {K : Type*} [Field K] [IsAlgClosed K]
    (hV : LinearVosperBSZ K) : LinearVosperAllChar K := by
  intro L _ _ V1 V2 _ _ h1 h2 hsum
  obtain ⟨g, g', a, hS, hT⟩ := hV L V1 V2 h1 h2 hsum
  have hchain : ∀ (h : L) (n : ℕ),
      Submodule.span K (Set.range fun j : Fin n => h * a ^ j.1) = polyChain K h a n := by
    intro h n; rw [polyChain]; congr 1; ext x; simp [mul_comm]
  -- a degenerate generator or ratio would force dimension `≤ 1`
  have hsmall : ∀ (h : L) (n : ℕ) (V : Submodule K L),
      V = Submodule.span K (Set.range fun j : Fin n => h * a ^ j.1) → 2 ≤ finrank K V →
      h ≠ 0 ∧ a ∉ Set.range (algebraMap K L) := by
    intro h n V hV h2V
    have hle : ∀ (c : K), a = algebraMap K L c → V ≤ K ∙ h := by
      intro c hc
      rw [hV, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show h * a ^ j.1 ∈ (K ∙ h : Set L)
      rw [hc, ← map_pow, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h)
    have hfin : finrank K (K ∙ h) ≤ 1 := by
      have := finrank_span_finset_le_card (R := K) ({h} : Finset L)
      simp only [Set.finrank, Finset.card_singleton] at this
      rwa [Finset.coe_singleton] at this
    refine ⟨fun h0 => ?_, fun ⟨c, hc⟩ => ?_⟩
    · subst h0
      have : V ≤ K ∙ (0 : L) := hle 0 (by
        exfalso
        have hV0 : V = ⊥ := by
          rw [hV, Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩; simp
        rw [hV0, finrank_bot] at h2V; omega)
      have := (Submodule.finrank_mono this).trans hfin
      omega
    · have := (Submodule.finrank_mono (hle c hc.symm)).trans hfin
      omega
  obtain ⟨hg, ha⟩ := hsmall g _ V1 hS h1
  obtain ⟨hg', -⟩ := hsmall g' _ V2 hT h2
  exact ⟨g, g', a, hg, hg', ha, hS.trans (hchain g _), hT.trans (hchain g' _)⟩

/-- Non-vacuity of the cited `LinearVosperBSZ`: its conclusion holds (proved here, via
Lemma 3(b) for `n = 2`) whenever `dim T = 2`. -/
theorem linearVosperBSZ_instance_dim_two {K : Type*} [Field K] [IsAlgClosed K]
    (L : Type*) [Field L] [Algebra K L] (S T : Submodule K L) [Module.Finite K S]
    [Module.Finite K T] (hS : 2 ≤ finrank K S) (hT : finrank K T = 2)
    (hST : finrank K ↥(S * T) = finrank K S + finrank K T - 1) :
    ∃ g g' a : L,
      S = Submodule.span K (Set.range fun j : Fin (finrank K S) => g * a ^ j.1) ∧
      T = Submodule.span K (Set.range fun j : Fin (finrank K T) => g' * a ^ j.1) := by
  obtain ⟨a, b, t, -, -, -, hS', hT'⟩ :=
    lemma_3b_linear_vosper_n2 S T hS hT (by rw [hST, hT]; omega)
  refine ⟨a, b, t, ?_, ?_⟩
  · conv_lhs => rw [hS']
    rw [polyChain]; congr 2; funext j; exact mul_comm _ _
  · conv_lhs => rw [hT']
    rw [polyChain, hT]; congr 2; funext j; exact mul_comm _ _

/-- **Theorem 4 (General-partition lower bound, fixed `N`).**  Let `F` be any field,
`p₁, p₃ ≥ 2`, `p₂ ≥ 1`, `m = p₁p₂`, `n = p₂p₃`, `Δ = binom(m+n-2, m-1)`.  Given the cited Segre
component bound and linear Vosper theorem over `AlgebraicClosure F`, no `N`-worker scheme over
`F` with `N ≥ (K₀-1)Δ + 1` has recovery threshold `K₀ ≤ m + n - 1`. -/
theorem theorem_4_no_scheme {F : Type*} [Field F]
    (hB : SegreLinearSectionComponents (AlgebraicClosure F))
    (hV : LinearVosperBSZ (AlgebraicClosure F))
    {p1 p2 p3 N K0 : ℕ} (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 2 ≤ p3)
    (hK0 : K0 ≤ p1 * p2 + p2 * p3 - 1)
    (hN : (K0 - 1) * segreDegree (p1 * p2) (p2 * p3) + 1 ≤ N)
    (S : LinearCodedScheme F p1 p2 p3 N) (hS : S.HasRecoveryThreshold K0) : False :=
  theorem_4_no_scheme_of_reduction hp1 hp2 hp3 hK0
    (functionFieldReduction_of_segre hB (by omega) (by omega) (by omega) hN)
    (linearVosperAllChar_of_BSZ hV) S hS

/-- **Theorem 4**, threshold form: `K*_F(p₁,p₂,p₃; N) ≥ p₁p₂ + p₂p₃` for every
`N ≥ (p₁p₂ + p₂p₃ - 2)Δ + 1`. -/
theorem theorem_4_optThresholdFinite_ge {F : Type*} [Field F]
    (hB : SegreLinearSectionComponents (AlgebraicClosure F))
    (hV : LinearVosperBSZ (AlgebraicClosure F))
    {p1 p2 p3 N : ℕ} (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 2 ≤ p3)
    (hN : (p1 * p2 + p2 * p3 - 2) * segreDegree (p1 * p2) (p2 * p3) + 1 ≤ N) :
    ((p1 * p2 + p2 * p3 : ℕ) : ℕ∞) ≤ optThresholdFinite F p1 p2 p3 N :=
  le_optThresholdFinite_of_no_scheme fun K0 hK0 S hS =>
    theorem_4_no_scheme hB hV hp1 hp2 hp3 (by omega)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1) hN) S hS

/-- **Theorem 4**, uniform form: `K*_F(p₁,p₂,p₃) ≥ p₁p₂ + p₂p₃` for `p₁, p₃ ≥ 2`. -/
theorem theorem_4_optThreshold_ge {F : Type*} [Field F]
    (hB : SegreLinearSectionComponents (AlgebraicClosure F))
    (hV : LinearVosperBSZ (AlgebraicClosure F))
    {p1 p2 p3 : ℕ} (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 2 ≤ p3) :
    ((p1 * p2 + p2 * p3 : ℕ) : ℕ∞) ≤ optThreshold F p1 p2 p3 := by
  apply le_sInf
  rintro k ⟨K0, _, rfl, hK0⟩
  by_contra hlt
  have hlt_nat : K0 < p1 * p2 + p2 * p3 := by exact_mod_cast not_le.mp hlt
  let N := max ((p1 * p2 + p2 * p3 - 2) * segreDegree (p1 * p2) (p2 * p3) + 1) K0
  have h1 : ((p1 * p2 + p2 * p3 : ℕ) : ℕ∞) ≤ optThresholdFinite F p1 p2 p3 N :=
    theorem_4_optThresholdFinite_ge hB hV hp1 hp2 hp3 (le_max_left _ _)
  have h2 : optThresholdFinite F p1 p2 p3 N ≤ K0 := hK0 N (le_max_right _ _)
  have h4 : p1 * p2 + p2 * p3 ≤ K0 := by exact_mod_cast h1.trans h2
  omega

/-- **Corollary 1(a):** over every infinite field `F`, `12 ≤ K*_F(2,3,2) ≤ 14`. -/
theorem cor_1a_232 {F : Type*} [Field F] [Infinite F]
    (hB : SegreLinearSectionComponents (AlgebraicClosure F))
    (hV : LinearVosperBSZ (AlgebraicClosure F)) :
    (12 : ℕ∞) ≤ optThreshold F 2 3 2 ∧ optThreshold F 2 3 2 ≤ 14 :=
  ⟨theorem_4_optThreshold_ge (p1 := 2) (p2 := 3) (p3 := 2) hB hV le_rfl (by norm_num) le_rfl,
    optThreshold_232_le_fourteen⟩

/-- **Corollary 1(b):** over every field `F` and every `p₂ ≥ 1`, `K*_F(2,p₂,2) ≥ 4p₂`, while
`R_F(2,p₂,2) ≤ 7⌊p₂/2⌋ + 4(p₂ mod 2) < 4p₂` for `p₂ ≥ 2` (`strassen_block_rank_2_p2_2`). -/
theorem cor_1b_2p22_lb {F : Type*} [Field F]
    (hB : SegreLinearSectionComponents (AlgebraicClosure F))
    (hV : LinearVosperBSZ (AlgebraicClosure F)) {p2 : ℕ} (hp2 : 1 ≤ p2) :
    ((4 * p2 : ℕ) : ℕ∞) ≤ optThreshold F 2 p2 2 := by
  have h := theorem_4_optThreshold_ge (F := F) (p1 := 2) (p2 := p2) (p3 := 2) hB hV
    le_rfl hp2 le_rfl
  rwa [show 2 * p2 + p2 * 2 = 4 * p2 by ring] at h

end Theorem4AndCorollary1

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
