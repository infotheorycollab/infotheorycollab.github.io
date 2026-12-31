import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Lemma 1 (`lem:wronskian`): Folded Wronskian Brascamp–Lieb Feasibility

Formalizes Lemma 1 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
- For any valid `FRS_{q, γ, s}[n, k]` code and any `m ≥ 2` distinct polynomials `S ⊆ F[X]_{<k}`
  with `p₀ ∈ S`, `V = span(S - p₀)`, `d₀ = dim(V)`, and block evaluation kernels `K_i ≤ V`:
  - If `k = 1`, total hits against size-`ℓ` input lists are at most `ℓ * n`.
  - If `k ≥ 2` and `s ≥ d₀`, the system `(K_i, (s - d₀ + 1) / (k - 1))_{i ∈ Fin n}` is
    BL-feasible on `V`.
  - Consequently, total hits are at most `ℓ * n + ((k - 1) / (s - d₀ + 1)) * C_BL(ℓ, S - p₀)`,
    and some message in `S` misses at least
    `n - (1 / m) * (ℓ * n + ((k - 1) / (s - d₀ + 1)) * C_BL(ℓ, S - p₀))` blocks.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module Polynomial Matrix

/-! ### Helper 0: Finite-Dimensionality of `degreeLT F k` -/

lemma finiteDimensional_degreeLT (F : Type*) [Field F] (k : ℕ) :
    FiniteDimensional F (Polynomial.degreeLT F k) := by
  let φ : Polynomial.degreeLT F k →ₗ[F] (Fin k → F) :=
    { toFun := fun f i => f.val.coeff i.val
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp }
  have hinj : Function.Injective φ := by
    intro f g hfg
    apply Subtype.ext
    ext m
    by_cases hm : m < k
    · exact congrFun hfg ⟨m, hm⟩
    · have hf : f.val.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.property) (by exact_mod_cast le_of_not_gt hm))
      have hg : g.val.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp g.property) (by exact_mod_cast le_of_not_gt hm))
      rw [hf, hg]
  exact Module.Finite.of_injective φ hinj

lemma coeff_mul_of_natDegree_le {F : Type*} [Field F] {p q : Polynomial F} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hxa : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hxa), zero_mul]
    · have hxb : b < x.2 := by
        by_contra hle
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hxb), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h

lemma finset_sum_count_le_card {α : Type*} [DecidableEq α] (s : Finset α) (m : Multiset α) :
    ∑ x ∈ s, m.count x ≤ m.card := by
  have hle : ∑ x ∈ s, m.count x ≤ ∑ x ∈ m.toFinset, m.count x := by
    have hsub : ∑ x ∈ s, m.count x = ∑ x ∈ s ∩ m.toFinset, m.count x := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro x _ hx
      have hnot : x ∉ m.toFinset := fun hm => hx (Finset.mem_inter.mpr ⟨‹_›, hm⟩)
      exact Multiset.count_eq_zero.mpr (by simpa using hnot)
    rw [hsub]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have heq : ∑ x ∈ m.toFinset, m.count x = m.card := by
    simp [Multiset.toFinset_sum_count_eq]
  omega

/-! ### Helper 1: Strictly Increasing Degree Basis -/

/-- Any subspace `U ≤ F[X]_{<k}` of dimension `d` admits a basis of `d` nonzero polynomials
with strictly increasing `natDegree`s `< k`. -/
lemma exists_strictMono_natDegree_basis {F : Type*} [Field F] {k : ℕ}
    (U : Submodule F (Polynomial F)) (hU : U ≤ Polynomial.degreeLT F k) :
    ∃ g : Fin (finrank F U) → Polynomial F,
      (∀ b, g b ∈ U) ∧
      (∀ b, g b ≠ 0) ∧
      (∀ b, (g b).natDegree < k) ∧
      StrictMono (fun b => (g b).natDegree) ∧
      LinearIndependent F g := by
  classical
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  haveI : FiniteDimensional F U := Submodule.finiteDimensional_of_le hU
  let M : ℕ → Submodule F (Polynomial F) := fun j => U ⊓ Polynomial.degreeLT F j
  have hM_le : ∀ j, M j ≤ Polynomial.degreeLT F k := fun j => le_trans inf_le_left hU
  have hM_fin : ∀ j, FiniteDimensional F (M j) := fun j =>
    Submodule.finiteDimensional_of_le (hM_le j)
  have hM_mono : ∀ j, M j ≤ M (j + 1) := by
    intro j f hf
    refine ⟨hf.1, Polynomial.mem_degreeLT.mpr ?_⟩
    exact lt_trans (Polynomial.mem_degreeLT.mp hf.2) (by exact_mod_cast Nat.lt_succ_self j)
  have hM_step : ∀ j, finrank F (M (j + 1)) ≤ finrank F (M j) + 1 := by
    intro j
    haveI := hM_fin j
    haveI := hM_fin (j + 1)
    let φ : M (j + 1) →ₗ[F] F :=
      { toFun := fun f => f.val.coeff j
        map_add' := fun x y => by simp
        map_smul' := fun a x => by simp }
    have hker : LinearMap.ker φ = Submodule.comap (M (j + 1)).subtype (M j) := by
      ext ⟨f, hf⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, M,
        Submodule.mem_inf, Polynomial.mem_degreeLT]
      constructor
      · intro hcoeff
        refine ⟨hf.1, ?_⟩
        by_cases hf0 : f = 0
        · subst hf0; simp
        · have hdeg1 : f.degree < ((j + 1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.mp hf.2
          have hlt : f.natDegree < j + 1 := by
            rw [Polynomial.degree_eq_natDegree hf0] at hdeg1
            exact_mod_cast hdeg1
          have hne : f.natDegree ≠ j := by
            intro heq
            have hlc : f.coeff j ≠ 0 := by
              rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
            exact hlc hcoeff
          have hlt' : f.natDegree < j := by omega
          rw [Polynomial.degree_eq_natDegree hf0]
          exact_mod_cast hlt'
      · intro ⟨_, hdeg⟩
        exact Polynomial.coeff_eq_zero_of_degree_lt hdeg
    have hrn := φ.finrank_range_add_finrank_ker
    have hr_le : finrank F (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa using this
    have hker_eq : finrank F (LinearMap.ker φ) = finrank F (M j) := by
      rw [hker]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hM_mono j))
    omega
  have hM0 : finrank F (M 0) = 0 := by
    have : M 0 = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      have hdeg := Polynomial.mem_degreeLT.mp hf.2
      by_contra hf0
      rw [Polynomial.degree_eq_natDegree hf0] at hdeg
      have : f.natDegree < 0 := by exact_mod_cast hdeg
      omega
    simp [this]
  have hMk : finrank F (M k) = finrank F U := by
    have : M k = U := inf_eq_left.mpr hU
    rw [this]
  let J : Finset ℕ := (Finset.range k).filter fun j => finrank F (M j) < finrank F (M (j + 1))
  have hJ_card : J.card = finrank F U := by
    have hsum : ∀ m, ((Finset.range m).filter fun j =>
        finrank F (M j) < finrank F (M (j + 1))).card = finrank F (M m) := by
      intro m
      induction m with
      | zero => simp [hM0]
      | succ m ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        have hstep := hM_step m
        have hle := Submodule.finrank_mono (hM_mono m)
        by_cases hlt : finrank F (M m) < finrank F (M (m + 1))
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
            Finset.card_insert_of_notMem (by simp), ih]
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ih]
          omega
    rw [← hMk]
    exact hsum k
  have hex_poly : ∀ j ∈ J, ∃ p : Polynomial F, p ∈ U ∧ p ≠ 0 ∧ p.natDegree = j := by
    intro j hj
    have hlt : finrank F (M j) < finrank F (M (j + 1)) := (Finset.mem_filter.mp hj).2
    have hne_sub : M j ≠ M (j + 1) := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hnot_le : ¬ (M (j + 1) ≤ M j) := fun hle => hne_sub (le_antisymm (hM_mono j) hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    rcases hnot_le with ⟨p, hp1, hp0⟩
    have hp_ne : p ≠ 0 := by
      intro h0; subst h0; exact hp0 (Submodule.zero_mem _)
    have hp_lt : p.natDegree < j + 1 := by
      have := Polynomial.mem_degreeLT.mp hp1.2
      rw [Polynomial.degree_eq_natDegree hp_ne] at this
      exact_mod_cast this
    have hp_ge : j ≤ p.natDegree := by
      by_contra hlt'
      push Not at hlt'
      apply hp0
      refine ⟨hp1.1, Polynomial.mem_degreeLT.mpr ?_⟩
      rw [Polynomial.degree_eq_natDegree hp_ne]
      exact_mod_cast hlt'
    exact ⟨p, hp1.1, hp_ne, by omega⟩
  let emb : Fin (finrank F U) ↪o ℕ := J.orderEmbOfFin hJ_card
  choose g hgU hgnz hgdeg using fun b : Fin (finrank F U) =>
    hex_poly (emb b) (Finset.orderEmbOfFin_mem J hJ_card b)
  refine ⟨g, hgU, hgnz, ?_, ?_, ?_⟩
  · intro b
    rw [hgdeg b]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J hJ_card b)).1
  · intro a b hab
    change (g a).natDegree < (g b).natDegree
    rw [hgdeg a, hgdeg b]
    exact emb.strictMono hab
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S_nz : Finset (Fin (finrank F U)) := Finset.univ.filter fun b => c b ≠ 0
    have hSnz_ne : S_nz.Nonempty := by
      rcases hne with ⟨b, hb⟩
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    let bmax := S_nz.max' hSnz_ne
    have hbmax_mem : bmax ∈ S_nz := Finset.max'_mem S_nz hSnz_ne
    have hc_max : c bmax ≠ 0 := (Finset.mem_filter.mp hbmax_mem).2
    have hcoeff0 : (∑ b, c b • g b).coeff (g bmax).natDegree = 0 := by
      rw [hc, Polynomial.coeff_zero]
    rw [show (∑ b, c b • g b).coeff (g bmax).natDegree =
        ∑ b, (c b • g b).coeff (g bmax).natDegree from
        map_sum (Polynomial.lcoeff F (g bmax).natDegree) _ _] at hcoeff0
    have hsingle : ∑ b : Fin (finrank F U), (c b • g b).coeff (g bmax).natDegree =
        c bmax * (g bmax).leadingCoeff := by
      rw [Finset.sum_eq_single bmax]
      · rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_natDegree]
      · intro b _ hne_b
        by_cases hcb : c b = 0
        · simp [hcb]
        · have hb_mem : b ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
          have hlt_b : b < bmax := lt_of_le_of_ne (Finset.le_max' S_nz b hb_mem) hne_b
          have hdeg_lt : (g b).natDegree < (g bmax).natDegree := by
            rw [hgdeg b, hgdeg bmax]
            exact emb.strictMono hlt_b
          rw [Polynomial.coeff_smul, smul_eq_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ bmax) h
    rw [hsingle] at hcoeff0
    exact mul_ne_zero hc_max (Polynomial.leadingCoeff_ne_zero.mpr (hgnz bmax)) hcoeff0

/-! ### Helper 2: Folded Wronskian Polynomial Properties -/

/-- The folded Wronskian matrix `(g_b(γ^j * X))_{b, j}` over `F[X]`. -/
def wronskianMatrix {F : Type*} [Field F] {d : ℕ} (γ : F) (g : Fin d → Polynomial F) :
    Matrix (Fin d) (Fin d) (Polynomial F) :=
  fun b j => (g b).comp (Polynomial.C (γ ^ j.val) * Polynomial.X)

/-- The folded Wronskian polynomial `W_γ(g) = det(g_b(γ^j * X))`. -/
def wronskianPoly {F : Type*} [Field F] {d : ℕ} (γ : F) (g : Fin d → Polynomial F) :
    Polynomial F :=
  Matrix.det (wronskianMatrix γ g)

lemma comp_C_mul_X_coeff {F : Type*} [Field F] (p : Polynomial F) (a : F) (m : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow]
    have h1 : Polynomial.C c * (Polynomial.C (a ^ n) * Polynomial.X ^ n) =
        Polynomial.C (c * a ^ n) * Polynomial.X ^ n := by
      rw [← mul_assoc, ← map_mul]
    rw [h1, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · have h' : n ≠ m := Ne.symm h
      simp [h, h']

lemma comp_C_mul_X_natDegree_le {F : Type*} [Field F] (p : Polynomial F) (a : F) :
    (p.comp (Polynomial.C a * Polynomial.X)).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [comp_C_mul_X_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]

/-- If `g_0, ..., g_{d-1}` are nonzero with strictly increasing degrees and `γ^{deg g_b}` are
pairwise distinct, then `wronskianPoly γ g ≠ 0` and its degree is at most `∑ b, deg g_b`. -/
lemma wronskianPoly_ne_zero_and_deg {F : Type*} [Field F] {d : ℕ} (γ : F)
    (g : Fin d → Polynomial F)
    (hgnz : ∀ b, g b ≠ 0)
    (hγ_inj : Function.Injective (fun b : Fin d => γ ^ (g b).natDegree)) :
    wronskianPoly γ g ≠ 0 ∧ (wronskianPoly γ g).natDegree ≤ ∑ b : Fin d, (g b).natDegree := by
  classical
  let D := ∑ b : Fin d, (g b).natDegree
  have hprod_deg : ∀ σ : Equiv.Perm (Fin d),
      (∏ b : Fin d, wronskianMatrix γ g (σ b) b).natDegree ≤ D := by
    intro σ
    calc
      (∏ b : Fin d, wronskianMatrix γ g (σ b) b).natDegree
          ≤ ∑ b : Fin d, (wronskianMatrix γ g (σ b) b).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ b : Fin d, (g (σ b)).natDegree :=
          Finset.sum_le_sum fun b _ => comp_C_mul_X_natDegree_le (g (σ b)) (γ ^ b.val)
      _ = D := Equiv.sum_comp σ (fun b => (g b).natDegree)
  have hdeg_le : (wronskianPoly γ g).natDegree ≤ D := by
    unfold wronskianPoly
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    exact le_trans (Polynomial.natDegree_smul_le _ _) (hprod_deg σ)
  have hprod_coeff : ∀ σ : Equiv.Perm (Fin d),
      (∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D =
        (∏ b : Fin d, (g b).leadingCoeff) * ∏ b : Fin d, (γ ^ (g (σ b)).natDegree) ^ b.val := by
    intro σ
    have hD_eq : D = ∑ b : Fin d, (g (σ b)).natDegree :=
      (Equiv.sum_comp σ (fun b => (g b).natDegree)).symm
    have hcoeff_prod :
        (∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff (∑ b : Fin d, (g (σ b)).natDegree) =
        ∏ b : Fin d, (wronskianMatrix γ g (σ b) b).coeff (g (σ b)).natDegree := by
      have hgen : ∀ (s : Finset (Fin d)),
          (∏ b ∈ s, wronskianMatrix γ g (σ b) b).coeff (∑ b ∈ s, (g (σ b)).natDegree) =
          ∏ b ∈ s, (wronskianMatrix γ g (σ b) b).coeff (g (σ b)).natDegree := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
          have hda : (wronskianMatrix γ g (σ a) a).natDegree ≤ (g (σ a)).natDegree :=
            comp_C_mul_X_natDegree_le (g (σ a)) (γ ^ a.val)
          have hds : (∏ b ∈ s, wronskianMatrix γ g (σ b) b).natDegree ≤
              ∑ b ∈ s, (g (σ b)).natDegree := by
            calc
              (∏ b ∈ s, wronskianMatrix γ g (σ b) b).natDegree
                  ≤ ∑ b ∈ s, (wronskianMatrix γ g (σ b) b).natDegree := Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ b ∈ s, (g (σ b)).natDegree :=
                  Finset.sum_le_sum fun b _ => comp_C_mul_X_natDegree_le (g (σ b)) (γ ^ b.val)
          rw [coeff_mul_of_natDegree_le hda hds, ih]
      exact hgen Finset.univ
    rw [hD_eq, hcoeff_prod]
    have hterm : ∀ b : Fin d,
        (wronskianMatrix γ g (σ b) b).coeff (g (σ b)).natDegree =
        (g (σ b)).leadingCoeff * (γ ^ (g (σ b)).natDegree) ^ b.val := by
      intro b
      unfold wronskianMatrix
      rw [comp_C_mul_X_coeff, Polynomial.leadingCoeff, ← pow_mul, mul_comm b.val, pow_mul]
    simp_rw [hterm, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun b => (g b).leadingCoeff)]
  have hcoeff_D : (wronskianPoly γ g).coeff D =
      (∏ b : Fin d, (g b).leadingCoeff) *
        Matrix.det (Matrix.vandermonde (fun b : Fin d => γ ^ (g b).natDegree)) := by
    unfold wronskianPoly
    rw [Matrix.det_apply,
      show (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D =
        ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ • ∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D from
        map_sum (Polynomial.lcoeff F D) _ _,
      Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hz := map_zsmul (Polynomial.lcoeff F D) (Equiv.Perm.sign σ : ℤ)
      (∏ b : Fin d, wronskianMatrix γ g (σ b) b)
    change (((Equiv.Perm.sign σ : ℤ) • ∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D) = _
    rw [show ((Equiv.Perm.sign σ : ℤ) • ∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D =
      (Equiv.Perm.sign σ : ℤ) • (∏ b : Fin d, wronskianMatrix γ g (σ b) b).coeff D from hz,
      hprod_coeff σ]
    simp only [Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]
    ring
  have hvand_ne : Matrix.det (Matrix.vandermonde (fun b : Fin d => γ ^ (g b).natDegree)) ≠ 0 := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun heq => ne_of_gt hj (hγ_inj heq))
  have hlc_ne : (∏ b : Fin d, (g b).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => Polynomial.leadingCoeff_ne_zero.mpr (hgnz b)
  have hne0 : wronskianPoly γ g ≠ 0 := by
    intro h0
    have := hcoeff_D
    rw [h0, Polynomial.coeff_zero] at this
    exact mul_ne_zero hlc_ne hvand_ne this.symm
  exact ⟨hne0, hdeg_le⟩

/-- Change of basis scales `wronskianPoly` by `C (det A)`. -/
lemma wronskianPoly_linear_comb {F : Type*} [Field F] {d : ℕ} (γ : F)
    (A : Matrix (Fin d) (Fin d) F) (g : Fin d → Polynomial F) :
    wronskianPoly γ (fun b => ∑ c : Fin d, Polynomial.C (A b c) * g c) =
      Polynomial.C (Matrix.det A) * wronskianPoly γ g := by
  unfold wronskianPoly
  have hmat : wronskianMatrix γ (fun b => ∑ c : Fin d, Polynomial.C (A b c) * g c) =
      A.map Polynomial.C * wronskianMatrix γ g := by
    funext b j
    simp only [wronskianMatrix, Matrix.mul_apply, Matrix.map_apply]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  rw [hmat, Matrix.det_mul]
  have hdetC : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det (Polynomial.C : F →+* Polynomial F) A).symm
  rw [hdetC]

/-- If the first `t` rows of a polynomial matrix are divisible by `q`, then `q ^ t ∣ det M`. -/
lemma pow_dvd_det_of_rows_dvd {F : Type*} [Field F] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (Polynomial F)) (q : Polynomial F) (t : ℕ) (ht : t ≤ d)
    (hdvd : ∀ b : Fin d, b.val < t → ∀ j : Fin d, q ∣ M b j) :
    q ^ t ∣ Matrix.det M := by
  classical
  let Q : Matrix (Fin d) (Fin d) (Polynomial F) :=
    fun b j => if h : b.val < t then Classical.choose (hdvd b h j) else M b j
  have hM : ∀ b j, M b j = (if b.val < t then q else 1) * Q b j := by
    intro b j
    by_cases h : b.val < t
    · dsimp only [Q]
      rw [dif_pos h, if_pos h]
      exact Classical.choose_spec (hdvd b h j)
    · dsimp only [Q]
      rw [dif_neg h, if_neg h, one_mul]
  have hdet : Matrix.det M = (∏ b : Fin d, if b.val < t then q else 1) * Matrix.det Q := by
    have hdiag : M = Matrix.diagonal (fun b : Fin d => if b.val < t then q else 1) * Q := by
      ext b j
      simp [Matrix.diagonal_mul, hM]
    rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ b : Fin d, if b.val < t then q else 1) = q ^ t := by
    rw [← Finset.prod_filter]
    have hcard : (Finset.univ.filter fun b : Fin d => b.val < t).card = t := by
      have hbij : (Finset.univ.filter fun b : Fin d => b.val < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
        · intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
        · intro b₁ _ b₂ _ h; exact Fin.ext h
        · intro m hm
          have hmt : m < t := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hmt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [Finset.prod_const, hcard]
  rw [hdet, hprod]
  exact dvd_mul_right _ _

/-! ### Helper 3: Affine Difference Span Equality -/

lemma affDiffSpan_le_degreeLT {F : Type*} [Field F] {k : ℕ} {S : Finset (Polynomial F)}
    (hS : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k) :
    affDiffSpan F S ≤ Polynomial.degreeLT F k := by
  rw [affDiffSpan, Submodule.span_le]
  rintro v ⟨p, hp, q, hq, rfl⟩
  exact (Polynomial.degreeLT F k).sub_mem (hS p hp) (hS q hq)

/-! ### Main Theorem: Lemma 1 (`lem:wronskian`) -/

/-- Block evaluation kernel `K_i = {f ∈ V : f(γ^j * α_i) = 0 for all 0 ≤ j < s}` inside `V`. -/
def frsEvalKernel {F : Type} [Field F] {s n : ℕ} (γ : F) (α : Fin n → F)
    (V : Submodule F (Polynomial F)) (i : Fin n) : Submodule F V where
  carrier := {f : V | ∀ j : Fin s, f.val.eval (γ ^ j.val * α i) = 0}
  add_mem' := fun ha hb j => by simp [ha j, hb j]
  zero_mem' := fun j => by simp
  smul_mem' := fun c x ha j => by
    change (c • x.val).eval (γ ^ j.val * α i) = 0
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ha j, mul_zero]

/-- **Lemma 1 (`lem:wronskian`), Part 1 (`k = 1` case)**:
When `k = 1`, against any size-`ℓ` input lists, the `m` codewords of `S` accrue at most `ℓ * n`
total hits. -/
theorem lemma_wronskian_k_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s n ℓ : ℕ} {γ : F} {α : Fin n → F} (hV : ValidFRS F s n 1 γ α)
    (S : Finset (Polynomial F)) (hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F 1)
    (Slist : Fin n → Finset (Fin s → F)) (hSlist : ∀ i, (Slist i).card ≤ ℓ) :
    ∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist ≤ ℓ * n := by
  have hswap : ∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist =
      ∑ i : Fin n, (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card := by
    unfold frsHitCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hdeg0 : ∀ f ∈ Polynomial.degreeLT F 1, f = Polynomial.C (f.coeff 0) := by
    intro f hf
    by_cases hf0 : f = 0
    · subst hf0; simp
    · have hlt : f.natDegree < 1 := by
        have h1 := Polynomial.mem_degreeLT.mp hf
        rw [Polynomial.degree_eq_natDegree hf0] at h1
        exact_mod_cast h1
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  calc
    ∑ i : Fin n, (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card
        ≤ ∑ i : Fin n, (Slist i).card := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hinj : Set.InjOn (fun f => frsCodeword (s := s) γ α f i)
              (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i) := by
            intro f hf g hg hfg
            have hfc := hdeg0 f (hS_deg f (Finset.mem_filter.mp hf).1)
            have hgc := hdeg0 g (hS_deg g (Finset.mem_filter.mp hg).1)
            let hj0 : Fin s := ⟨0, hV.hs⟩
            have hev := congrFun hfg hj0
            change f.eval (γ ^ hj0.val * α i) = g.eval (γ ^ hj0.val * α i) at hev
            rw [hfc, hgc, Polynomial.eval_C, Polynomial.eval_C] at hev
            rw [hfc, hgc, hev]
          have hsub : (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).image
              (fun f => frsCodeword (s := s) γ α f i) ⊆ Slist i := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
            exact (Finset.mem_filter.mp hf).2
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
    _ ≤ ∑ _i : Fin n, ℓ := Finset.sum_le_sum fun i _ => hSlist i
    _ = ℓ * n := by simp [mul_comm]

/-- Given a `d`-dimensional subspace `U_poly ≤ F[X]` with basis `g : Fin d → F[X]` such that
`wronskianPoly γ g ≠ 0`, and a subspace `KU ≤ U_poly` of dimension `t` whose elements all vanish
on `{γ^u * α : u < s}`, the polynomial `(X - C (γ^r * α))^t` divides `wronskianPoly γ g` for
every `r + d ≤ s`. -/
lemma wronskianPoly_rootMultiplicity_ge {F : Type*} [Field F] {d s : ℕ}
    (γ α₀ : F) (U_poly : Submodule F (Polynomial F)) [FiniteDimensional F U_poly]
    (hU_finrank : finrank F U_poly = d) (hd_pos : 1 ≤ d)
    (g : Fin d → Polynomial F) (hgU : ∀ b, g b ∈ U_poly) (hgli : LinearIndependent F g)
    (hW_ne0 : wronskianPoly γ g ≠ 0)
    (KU : Submodule F U_poly)
    (hKU_vanish : ∀ p ∈ KU, ∀ u : Fin s, p.val.eval (γ ^ u.val * α₀) = 0)
    (r : Fin (s - d + 1)) (hd_le_s : d ≤ s) :
    finrank F KU ≤ (wronskianPoly γ g).rootMultiplicity (γ ^ r.val * α₀) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let t := finrank F KU
  have ht_le : t ≤ d := by rw [← hU_finrank]; exact Submodule.finrank_le KU
  haveI : Module.Free F KU := Module.Free.of_divisionRing F KU
  let bKU := Module.finBasis F KU
  let g_U : Fin d → U_poly := fun b => ⟨g b, hgU b⟩
  have hg_U_li : LinearIndependent F g_U := by
    rw [Fintype.linearIndependent_iff] at hgli ⊢
    intro c hc
    apply hgli c
    have := congrArg Subtype.val hc
    simpa [g_U] using this
  let basis_g : Basis (Fin d) F U_poly :=
    basisOfLinearIndependentOfCardEqFinrank hg_U_li (by simp [hU_finrank])
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl KU
  haveI : Module.Free F C := Module.Free.of_divisionRing F C
  let bC := Module.finBasis F C
  have hdim_C : finrank F KU + finrank F C = d := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    simpa [hU_finrank] using this
  let h_U : Fin d → U_poly := fun b =>
    if hbt : b.val < t then
      (bKU ⟨b.val, hbt⟩).val
    else
      (bC ⟨b.val - t, by omega⟩).val
  have hh_U_li : LinearIndependent F h_U := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let s1 : U_poly := ∑ b : Fin d with b.val < t, c b • h_U b
    let s2 : U_poly := ∑ b : Fin d with ¬ (b.val < t), c b • h_U b
    have hs1_mem : s1 ∈ KU := by
      apply Submodule.sum_mem
      intro b hb
      have hbt := (Finset.mem_filter.mp hb).2
      have hval : h_U b = (bKU ⟨b.val, hbt⟩).val := dif_pos hbt
      rw [hval]
      exact Submodule.smul_mem _ _ (bKU _).property
    have hs2_mem : s2 ∈ C := by
      apply Submodule.sum_mem
      intro b hb
      have hbt := (Finset.mem_filter.mp hb).2
      have hval : h_U b = (bC ⟨b.val - t, by omega⟩).val := dif_neg hbt
      rw [hval]
      exact Submodule.smul_mem _ _ (bC _).property
    have hsum_eq : s1 + s2 = 0 :=
      (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun b : Fin d => b.val < t) (f := fun b => c b • h_U b)).trans hc
    have hs1_zero : s1 = 0 := by
      have hmem : s1 ∈ KU ⊓ C := by
        refine ⟨hs1_mem, ?_⟩
        have : s1 = -s2 := eq_neg_of_add_eq_zero_left hsum_eq
        rw [this]; exact C.neg_mem hs2_mem
      rw [hC.inf_eq_bot] at hmem
      exact hmem
    have hs2_zero : s2 = 0 := by
      rw [hs1_zero, zero_add] at hsum_eq; exact hsum_eq
    intro b
    by_cases hbt : b.val < t
    · let c1 : Fin t → F := fun j => c ⟨j.val, lt_of_lt_of_le j.isLt ht_le⟩
      have hc1 : ∑ j : Fin t, c1 j • bKU j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hs1_zero]
        symm
        refine Finset.sum_bij (fun (b' : Fin d) hb' =>
            (⟨b'.val, (Finset.mem_filter.mp hb').2⟩ : Fin t)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ _ b₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro j _
          exact ⟨⟨j.val, lt_of_lt_of_le j.isLt ht_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
        · intro b' hb'
          have hbt' := (Finset.mem_filter.mp hb').2
          have hval : h_U b' = (bKU ⟨b'.val, hbt'⟩).val := dif_pos hbt'
          rw [hval]; rfl
      have h0 : bKU.repr (∑ j : Fin t, c1 j • bKU j) ⟨b.val, hbt⟩ = 0 := by
        rw [hc1, map_zero, Finsupp.zero_apply]
      rw [map_sum, show (∑ j : Fin t, bKU.repr (c1 j • bKU j)) ⟨b.val, hbt⟩ =
        ∑ j : Fin t, bKU.repr (c1 j • bKU j) ⟨b.val, hbt⟩ from
          map_sum (Finsupp.applyAddHom (M := F) (⟨b.val, hbt⟩ : Fin t)) _ _] at h0
      rw [Finset.sum_eq_single ⟨b.val, hbt⟩] at h0
      · rw [map_smul, Finsupp.smul_apply, bKU.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one] at h0
        simpa [c1] using h0
      · intro j _ hne
        rw [map_smul, Finsupp.smul_apply, bKU.repr_self, Finsupp.single_eq_of_ne hne.symm,
          smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let c2 : Fin (finrank F C) → F := fun j => c ⟨j.val + t, by omega⟩
      have hc2 : ∑ j : Fin (finrank F C), c2 j • bC j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hs2_zero]
        symm
        refine Finset.sum_bij (fun (b' : Fin d) hb' =>
            (⟨b'.val - t, by have := (Finset.mem_filter.mp hb').2; omega⟩ : Fin (finrank F C)))
            ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2
          have h2 := (Finset.mem_filter.mp hb₂).2
          have hval := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + t, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ (j.val + t < t) by omega⟩,
            by ext; simp⟩
        · intro b' hb'
          have hbt' := (Finset.mem_filter.mp hb').2
          have hval : h_U b' = (bC ⟨b'.val - t, by omega⟩).val := dif_neg hbt'
          rw [hval]
          change c b' • (bC ⟨b'.val - t, by omega⟩).val =
            (c ⟨b'.val - t + t, by omega⟩ • bC ⟨b'.val - t, by omega⟩).val
          have : b'.val - t + t = b'.val := Nat.sub_add_cancel (by omega)
          congr 2; exact Fin.ext this.symm
      have h0 : bC.repr (∑ j : Fin (finrank F C), c2 j • bC j) ⟨b.val - t, by omega⟩ = 0 := by
        rw [hc2, map_zero, Finsupp.zero_apply]
      rw [map_sum, show (∑ j : Fin (finrank F C), bC.repr (c2 j • bC j)) ⟨b.val - t, by omega⟩ =
        ∑ j : Fin (finrank F C), bC.repr (c2 j • bC j) ⟨b.val - t, by omega⟩ from
          map_sum (Finsupp.applyAddHom (M := F) (⟨b.val - t, by omega⟩ : Fin (finrank F C))) _ _] at h0
      rw [Finset.sum_eq_single ⟨b.val - t, by omega⟩] at h0
      · rw [map_smul, Finsupp.smul_apply, bC.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one] at h0
        have : b.val - t + t = b.val := Nat.sub_add_cancel (by omega)
        simpa [c2, this] using h0
      · intro j _ hne
        rw [map_smul, Finsupp.smul_apply, bC.repr_self, Finsupp.single_eq_of_ne hne.symm,
          smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  let basis_h : Basis (Fin d) F U_poly :=
    basisOfLinearIndependentOfCardEqFinrank hh_U_li (by simp [hU_finrank])
  let A : Matrix (Fin d) (Fin d) F := fun b c => basis_g.repr (h_U b) c
  let B : Matrix (Fin d) (Fin d) F := fun c b => basis_h.repr (g_U c) b
  have hAB : A * B = 1 := by
    ext b₁ b₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [A, B]
    have hrep := basis_g.sum_repr (h_U b₁)
    have hmap := congrArg (fun v => basis_h.repr v b₂) hrep
    rw [map_sum, show (∑ c : Fin d, basis_h.repr (basis_g.repr (h_U b₁) c • basis_g c)) b₂ =
      ∑ c : Fin d, basis_h.repr (basis_g.repr (h_U b₁) c • basis_g c) b₂ from
        map_sum (Finsupp.applyAddHom b₂) _ _] at hmap
    have hterm : ∀ c : Fin d, basis_h.repr (basis_g.repr (h_U b₁) c • basis_g c) b₂ =
        basis_g.repr (h_U b₁) c * basis_h.repr (g_U c) b₂ := by
      intro c
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hbg : basis_g c = g_U c := by simp [basis_g]
      rw [hbg]
    simp_rw [hterm] at hmap
    have hbh : basis_h.repr (h_U b₁) b₂ = if b₁ = b₂ then 1 else 0 := by
      have h1 : h_U b₁ = basis_h b₁ := by simp [basis_h]
      rw [h1, basis_h.repr_self, Finsupp.single_apply]
    rw [hmap, hbh]
  have hA_det_ne : Matrix.det A ≠ 0 := by
    intro h0
    have h1 : Matrix.det (A * B) = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hh_eq : ∀ b : Fin d, (h_U b).val = ∑ c : Fin d, Polynomial.C (A b c) * g c := by
    intro b
    have := basis_g.sum_repr (h_U b)
    have hval := congrArg Subtype.val this
    rw [Submodule.coe_sum] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hbg : basis_g c = g_U c := by simp [basis_g]
    rw [hbg]
    change (A b c • g c) = Polynomial.C (A b c) * g c
    exact Polynomial.smul_eq_C_mul _
  have hWh : wronskianPoly γ (fun b => (h_U b).val) =
      Polynomial.C (Matrix.det A) * wronskianPoly γ g := by
    conv_lhs => arg 2; ext b; rw [hh_eq b]
    exact wronskianPoly_linear_comb γ A g
  have hdvd : (Polynomial.X - Polynomial.C (γ ^ r.val * α₀)) ^ t ∣
      wronskianPoly γ (fun b => (h_U b).val) := by
    apply pow_dvd_det_of_rows_dvd _ _ t ht_le
    intro b hbt j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    unfold wronskianMatrix
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ← mul_assoc, ← pow_add]
    have hbKU : h_U b ∈ KU := by
      have hval : h_U b = (bKU ⟨b.val, hbt⟩).val := dif_pos hbt
      rw [hval]; exact (bKU _).property
    have hsum_lt : j.val + r.val < s := by omega
    exact hKU_vanish (h_U b) hbKU ⟨j.val + r.val, hsum_lt⟩
  have hdvd_g : (Polynomial.X - Polynomial.C (γ ^ r.val * α₀)) ^ t ∣ wronskianPoly γ g := by
    rw [hWh] at hdvd
    rcases hdvd with ⟨q, hq⟩
    refine ⟨Polynomial.C (Matrix.det A)⁻¹ * q, ?_⟩
    have h1 : Polynomial.C (Matrix.det A)⁻¹ * (Polynomial.C (Matrix.det A) * wronskianPoly γ g) =
        wronskianPoly γ g := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA_det_ne, map_one, one_mul]
    rw [← h1, hq]; ring
  exact (Polynomial.le_rootMultiplicity_iff hW_ne0).mpr hdvd_g

/-- **Lemma 1 (`lem:wronskian`), Part 2 (Folded Wronskian BL Feasibility)**:
If `k ≥ 2` and `s ≥ d₀ = dim(V)`, then the evaluation kernels `(K_i, (s - d₀ + 1)/(k - 1))`
form a BL-feasible system on `V = span(S - S)`. -/
theorem lemma_wronskian_bl_feasible {F : Type} [Field F] [Fintype F]
    {s n k : ℕ} {γ : F} {α : Fin n → F} (hV : ValidFRS F s n k γ α)
    (hk2 : 2 ≤ k)
    (S : Finset (Polynomial F)) (hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k)
    (hs_ge : finrank F (affDiffSpan F S) ≤ s) :
    let V := affDiffSpan F S
    let d₀ := finrank F V
    letI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
    letI : FiniteDimensional F V :=
      Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
    BLFeasible (F := F) (V := V) (frsEvalKernel (s := s) γ α V)
      (fun _ : Fin n => ((s - d₀ + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  classical
  intro V d₀
  have hV_le : V ≤ Polynomial.degreeLT F k := affDiffSpan_le_degreeLT hS_deg
  have : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  have : FiniteDimensional F V := Submodule.finiteDimensional_of_le hV_le
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun U => ?_⟩
  let d := finrank F U
  by_cases hd0 : d = 0
  · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp hd0
    subst hUbot
    have hzero : ∀ x : Fin n, finrank F ↥(frsEvalKernel (s := s) γ α V x ⊓ ⊥) = 0 := fun x => by
      rw [inf_bot_eq, finrank_bot]
    simp [hzero]
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_le_d₀ : d ≤ d₀ := Submodule.finrank_le U
  have hd_le_s : d ≤ s := le_trans hd_le_d₀ hs_ge
  let U_poly : Submodule F (Polynomial F) := U.map V.subtype
  have hU_poly_le : U_poly ≤ Polynomial.degreeLT F k := by
    intro p hp
    rcases Submodule.mem_map.mp hp with ⟨v, _, rfl⟩
    exact hV_le v.property
  have : FiniteDimensional F U_poly := Submodule.finiteDimensional_of_le hU_poly_le
  have hU_finrank : finrank F U_poly = d :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype Subtype.val_injective U).symm
  obtain ⟨g₀, hg₀U, hg₀nz, hg₀deg, hg₀mono, hg₀li⟩ :=
    exists_strictMono_natDegree_basis U_poly hU_poly_le
  let g : Fin d → Polynomial F := fun b => g₀ (b.cast hU_finrank.symm)
  have hgU : ∀ b, g b ∈ U_poly := fun b => hg₀U _
  have hgnz : ∀ b, g b ≠ 0 := fun b => hg₀nz _
  have hgdeg : ∀ b, (g b).natDegree < k := fun b => hg₀deg _
  have hgmono : StrictMono (fun b => (g b).natDegree) := fun a b hab => hg₀mono hab
  have hgli : LinearIndependent F g := hg₀li.comp _ (Fin.cast_injective _)
  have hγ_inj : Function.Injective (fun b : Fin d => γ ^ (g b).natDegree) := by
    intro a b hab
    change γ ^ (g a).natDegree = γ ^ (g b).natDegree at hab
    have hlt_a : (g a).natDegree < orderOf γ := by
      rw [hV.hγ_gen]; have := hgdeg a; have := hV.hk_le; have := hV.hq; omega
    have hlt_b : (g b).natDegree < orderOf γ := by
      rw [hV.hγ_gen]; have := hgdeg b; have := hV.hk_le; have := hV.hq; omega
    have heq_deg : (g a).natDegree = (g b).natDegree := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : γ ^ ((g b).natDegree - (g a).natDegree) = 1 := by
          have h1 : γ ^ (g a).natDegree * γ ^ ((g b).natDegree - (g a).natDegree) =
              γ ^ (g b).natDegree := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          have h2 : γ ^ (g a).natDegree ≠ 0 := pow_ne_zero _ hV.hγ_ne
          exact mul_left_cancel₀ h2 (by rw [h1, hab, mul_one])
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hpos : 0 < (g b).natDegree - (g a).natDegree := Nat.sub_pos_of_lt hlt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hpow : γ ^ ((g a).natDegree - (g b).natDegree) = 1 := by
          have h1 : γ ^ (g b).natDegree * γ ^ ((g a).natDegree - (g b).natDegree) =
              γ ^ (g a).natDegree := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          have h2 : γ ^ (g b).natDegree ≠ 0 := pow_ne_zero _ hV.hγ_ne
          exact mul_left_cancel₀ h2 (by rw [h1, ← hab, mul_one])
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hpos : 0 < (g a).natDegree - (g b).natDegree := Nat.sub_pos_of_lt hgt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    exact hgmono.injective heq_deg
  obtain ⟨hW_ne0, hW_deg⟩ := wronskianPoly_ne_zero_and_deg γ g hgnz hγ_inj
  have hW_deg_le : (wronskianPoly γ g).natDegree ≤ d * (k - 1) := by
    calc
      (wronskianPoly γ g).natDegree ≤ ∑ b : Fin d, (g b).natDegree := hW_deg
      _ ≤ ∑ _b : Fin d, (k - 1) := Finset.sum_le_sum fun b _ => by have := hgdeg b; omega
      _ = d * (k - 1) := by simp
  have hmult : ∀ (i : Fin n) (r : Fin (s - d + 1)),
      finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) ≤
        (wronskianPoly γ g).rootMultiplicity (γ ^ r.val * α i) := by
    intro i r
    let KU_poly : Submodule F U_poly :=
      { carrier := {p : U_poly | ∀ j : Fin s, p.val.eval (γ ^ j.val * α i) = 0}
        add_mem' := fun ha hb j => by simp [ha j, hb j]
        zero_mem' := fun j => by simp
        smul_mem' := fun c x ha j => by
          change (c • x.val).eval (γ ^ j.val * α i) = 0
          rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ha j, mul_zero] }
    have hKU_fin : finrank F KU_poly = finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) := by
      let eU := Submodule.equivMapOfInjective V.subtype Subtype.val_injective U
      let eKU : ↥(frsEvalKernel (s := s) γ α V i ⊓ U) ≃ₗ[F] KU_poly :=
        { toFun := fun x => ⟨eU ⟨x.val, x.property.2⟩, fun j => x.property.1 j⟩
          map_add' := fun x y => Subtype.ext (Subtype.ext rfl)
          map_smul' := fun c x => Subtype.ext (Subtype.ext rfl)
          invFun := fun y => ⟨(eU.symm y.val).val, ⟨fun j => by
              have hval : ((eU.symm y.val).val : Polynomial F) = y.val.val := by
                have := eU.apply_symm_apply y.val
                exact congrArg Subtype.val this
              rw [hval]; exact y.property j,
            (eU.symm y.val).property⟩⟩
          left_inv := fun x => by
            apply Subtype.ext
            show (eU.symm (eU ⟨x.val, x.property.2⟩)).val = x.val
            rw [eU.symm_apply_apply]
          right_inv := fun y => by
            apply Subtype.ext
            exact eU.apply_symm_apply y.val }
      exact (LinearEquiv.finrank_eq eKU).symm
    rw [← hKU_fin]
    exact wronskianPoly_rootMultiplicity_ge γ (α i) U_poly hU_finrank hd_pos g hgU hgli hW_ne0
      KU_poly (fun p hp u => hp u) r hd_le_s
  let pts : Finset (Fin n × Fin (s - d + 1)) := Finset.univ
  have hinj_pts : Function.Injective (fun p : Fin n × Fin (s - d + 1) => γ ^ p.2.val * α p.1) := by
    intro p₁ p₂ hp
    have hp' := hV.hdistinct (a₁ := (p₁.1, ⟨p₁.2.val, by omega⟩))
      (a₂ := (p₂.1, ⟨p₂.2.val, by omega⟩)) hp
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hp').1
    have h2 : p₁.2 = p₂.2 := Fin.ext (Fin.mk.inj (Prod.mk.inj hp').2)
    exact Prod.ext h1 h2
  have hsum_mult : ∑ p ∈ pts, (wronskianPoly γ g).rootMultiplicity (γ ^ p.2.val * α p.1) ≤
      (wronskianPoly γ g).natDegree := by
    have h1 : ∑ p ∈ pts, (wronskianPoly γ g).rootMultiplicity (γ ^ p.2.val * α p.1) =
        ∑ x ∈ pts.image (fun p => γ ^ p.2.val * α p.1),
          (wronskianPoly γ g).rootMultiplicity x := by
      rw [Finset.sum_image (fun a _ b _ h => hinj_pts h)]
    rw [h1]
    have h2 : ∑ x ∈ pts.image (fun p => γ ^ p.2.val * α p.1),
        (wronskianPoly γ g).rootMultiplicity x ≤ (wronskianPoly γ g).roots.card := by
      simp_rw [← Polynomial.count_roots]
      exact finset_sum_count_le_card _ _
    exact le_trans h2 (Polynomial.card_roots' _)
  have hnat_ineq : (s - d + 1) * ∑ i : Fin n, finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) ≤
      d * (k - 1) := by
    calc
      (s - d + 1) * ∑ i : Fin n, finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U)
          = ∑ p ∈ pts, finrank F ↥(frsEvalKernel (s := s) γ α V p.1 ⊓ U) := by
            show (s - d + 1) * ∑ i : Fin n, finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) =
              ∑ p : Fin n × Fin (s - d + 1), finrank F ↥(frsEvalKernel (s := s) γ α V p.1 ⊓ U)
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (by simp [Finset.sum_const] :
              (s - d + 1) * finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) =
              ∑ _y : Fin (s - d + 1), finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U))
      _ ≤ ∑ p ∈ pts, (wronskianPoly γ g).rootMultiplicity (γ ^ p.2.val * α p.1) :=
            Finset.sum_le_sum fun p _ => hmult p.1 p.2
      _ ≤ (wronskianPoly γ g).natDegree := hsum_mult
      _ ≤ d * (k - 1) := hW_deg_le
  have hnat_d₀ : (s - d₀ + 1) * ∑ i : Fin n, finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) ≤
      d * (k - 1) := by
    have hle_s : s - d₀ + 1 ≤ s - d + 1 := by omega
    exact le_trans (Nat.mul_le_mul_right _ hle_s) hnat_ineq
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ hk1_pos]
  have hcast : (((s - d₀ + 1 : ℕ) : ℝ) *
      ∑ i : Fin n, (finrank F ↥(frsEvalKernel (s := s) γ α V i ⊓ U) : ℝ)) ≤
      (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat_d₀
  exact hcast

/-- **Lemma 1 (`lem:wronskian`), Part 3 (Hit and Miss Bounds from `C_BL`)**:
For any valid FRS code with `k ≥ 2`, `s ≥ d₀`, and any `m ≥ 2` messages `S ⊆ F[X]_{<k}` with
`p₀ ∈ S`, if `S - p₀` (viewed inside `V = span(S - S)`) has `C_BL(ℓ, S - p₀) ≤ B`, then:
- total hits against any size-`ℓ` input lists are at most `ℓ * n + ((k - 1) / (s - d₀ + 1)) * B`,
- some message `f ∈ S` misses at least `n - (1 / m) * (ℓ * n + ((k - 1) / (s - d₀ + 1)) * B)` blocks. -/
theorem lemma_wronskian_hit_miss_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s n k ℓ : ℕ} {γ : F} {α : Fin n → F} (hV : ValidFRS F s n k γ α)
    (hk2 : 2 ≤ k)
    (S : Finset (Polynomial F)) (hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k)
    (p₀ : Polynomial F) (hp₀ : p₀ ∈ S)
    (hs_ge : finrank F (affDiffSpan F S) ≤ s)
    (B : ℝ)
    (hB : ∀ (N : ℕ) (K : Fin N → Submodule F (affDiffSpan F S)) (w : Fin N → ℝ),
      letI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
      letI : FiniteDimensional F (affDiffSpan F S) :=
        Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
      BLFeasible K w →
      ∑ i : Fin N, w i *
        (deltaEll ℓ (S.attach.image fun f => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)) (K i) : ℝ) ≤ B)
    (Slist : Fin n → Finset (Fin s → F)) (hSlist : ∀ i, (Slist i).card ≤ ℓ) :
    let d₀ := finrank F (affDiffSpan F S)
    ((∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist : ℕ) : ℝ) ≤
      (ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B ∧
    ∃ f ∈ S,
      (n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B) / (S.card : ℝ) ≤
        (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) := by
  classical
  intro d₀
  let V := affDiffSpan F S
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  haveI : FiniteDimensional F V := Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
  let S_sub : Finset V := S.attach.image fun f =>
    ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
  have hblock : ∀ i : Fin n,
      (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card ≤
        ℓ + deltaEll ℓ S_sub (frsEvalKernel (s := s) γ α V i) := by
    intro i
    let Ki := frsEvalKernel (s := s) γ α V i
    let H := S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i
    let φ : S → V ⧸ Ki := fun f =>
      Ki.mkQ ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
    let T : Finset (V ⧸ Ki) := (S.attach.filter fun f => frsCodeword (s := s) γ α f.val i ∈ Slist i).image φ
    have hT_sub : T ⊆ S_sub.image Ki.mkQ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨f, _, rfl⟩
      exact Finset.mem_image_of_mem Ki.mkQ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    have hT_card : T.card ≤ ℓ := by
      have hsub_sym : T.card ≤ (Slist i).card := by
        have hex : ∀ q ∈ T, ∃ f : S, frsCodeword (s := s) γ α f.val i ∈ Slist i ∧ φ f = q := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
          exact ⟨f, (Finset.mem_filter.mp hf).2, rfl⟩
        let pick : T → Fin s → F := fun q =>
          frsCodeword (s := s) γ α (Classical.choose (hex q.val q.property)).val i
        have hpick_mem : ∀ q : T, pick q ∈ Slist i := fun q =>
          (Classical.choose_spec (hex q.val q.property)).1
        have hpick_inj : Function.Injective pick := by
          intro q₁ q₂ heq
          apply Subtype.ext
          have h1 := (Classical.choose_spec (hex q₁.val q₁.property)).2
          have h2 := (Classical.choose_spec (hex q₂.val q₂.property)).2
          rw [← h1, ← h2]
          let f₁ := Classical.choose (hex q₁.val q₁.property)
          let f₂ := Classical.choose (hex q₂.val q₂.property)
          let v₁ : V := ⟨f₁.val - p₀, Submodule.subset_span ⟨f₁.val, f₁.property, p₀, hp₀, rfl⟩⟩
          let v₂ : V := ⟨f₂.val - p₀, Submodule.subset_span ⟨f₂.val, f₂.property, p₀, hp₀, rfl⟩⟩
          change Submodule.Quotient.mk v₁ = Submodule.Quotient.mk v₂
          rw [Submodule.Quotient.eq]
          intro j
          change (v₁.val - v₂.val).eval (γ ^ j.val * α i) = 0
          have hevj := congrFun heq j
          simp only [pick, frsCodeword] at hevj
          change ((f₁.val - p₀) - (f₂.val - p₀)).eval (γ ^ j.val * α i) = 0
          simp only [Polynomial.eval_sub]
          have hfeq : f₁.val.eval (γ ^ j.val * α i) = f₂.val.eval (γ ^ j.val * α i) := hevj
          rw [hfeq]; ring
        have hcard_eq : T.card = (Finset.univ.image pick).card := by
          rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
        rw [hcard_eq]
        exact Finset.card_le_card fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
          exact hpick_mem q
      exact le_trans hsub_sym (hSlist i)
    have hH_le : H.card ≤ ∑ q ∈ T, fiberCard S_sub Ki q := by
      have hH_eq : H.card = (S.attach.filter fun f => frsCodeword (s := s) γ α f.val i ∈ Slist i).card := by
        refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).1⟩) ?_ ?_ ?_
        · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hf).2⟩
        · intro _ _ _ _ h; exact Subtype.mk.inj h
        · intro f hf; exact ⟨f.val, Finset.mem_filter.mpr ⟨f.property, (Finset.mem_filter.mp hf).2⟩, rfl⟩
      rw [hH_eq, Finset.card_eq_sum_card_fiberwise (f := φ) (t := T)
        (fun f hf => Finset.mem_image_of_mem φ hf)]
      refine Finset.sum_le_sum fun q _ => ?_
      unfold fiberCard
      refine Finset.card_le_card_of_injOn (fun f => ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩) ?_ ?_
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hf.2⟩
      · intro f₁ _ f₂ _ heq
        apply Subtype.ext
        have := congrArg Subtype.val heq
        exact sub_left_injective this
    have hsplit : ∑ q ∈ T, fiberCard S_sub Ki q = T.card + ∑ q ∈ T, (fiberCard S_sub Ki q - 1) := by
      have h1 : ∑ q ∈ T, (1 + (fiberCard S_sub Ki q - 1)) = ∑ q ∈ T, fiberCard S_sub Ki q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hpos := fiberCard_pos (S := S_sub) (K := Ki) (hT_sub hq)
        omega
      rw [← h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hdelta := le_deltaEll_of_subset (ℓ := ℓ) (S := S_sub) (K := Ki) T hT_sub hT_card
    change H.card ≤ ℓ + deltaEll ℓ S_sub Ki
    omega
  have hBL := lemma_wronskian_bl_feasible hV hk2 S hS_deg hs_ge
  have hB_sum := hB n (frsEvalKernel (s := s) γ α V)
    (fun _ : Fin n => ((s - d₀ + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) hBL
  have hs_pos : (0 : ℝ) < ((s - d₀ + 1 : ℕ) : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hdelta_sum : (∑ i : Fin n, (deltaEll ℓ S_sub (frsEvalKernel (s := s) γ α V i) : ℝ)) ≤
      ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B := by
    rw [← Finset.mul_sum] at hB_sum
    have h1 := mul_le_mul_of_nonneg_left hB_sum (div_nonneg (le_of_lt hk1_pos) (le_of_lt hs_pos))
    have hcancel : (((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ)) *
        (((s - d₀ + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) = 1 := by field_simp
    rwa [← mul_assoc, hcancel, one_mul] at h1
  have hswap : ∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist =
      ∑ i : Fin n, (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card := by
    unfold frsHitCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hhit_bound : ((∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist : ℕ) : ℝ) ≤
      (ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B := by
    rw [hswap, Nat.cast_sum]
    calc
      ∑ i : Fin n, ((S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card : ℝ)
          ≤ ∑ i : Fin n, ((ℓ : ℝ) + (deltaEll ℓ S_sub (frsEvalKernel (s := s) γ α V i) : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact_mod_cast hblock i
      _ = (ℓ : ℝ) * (n : ℝ) + ∑ i : Fin n, (deltaEll ℓ S_sub (frsEvalKernel (s := s) γ α V i) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
      _ ≤ (ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B := by linarith
  refine ⟨hhit_bound, ?_⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p₀, hp₀⟩
  by_contra hnone
  push Not at hnone
  have hsum_miss : ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) <
      (S.card : ℝ) * ((n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B) / (S.card : ℝ)) := by
    calc
      ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ)
          < ∑ _f ∈ S, ((n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B) / (S.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨p₀, hp₀⟩ hnone
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmiss_hit : ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) +
      ((∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist : ℕ) : ℝ) = (S.card : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) +
        (frsHitCount (frsCodeword (s := s) γ α f) Slist : ℝ) = (n : ℝ) := fun f _ => by
      exact_mod_cast frsMissCount_add_frsHitCount (frsCodeword (s := s) γ α f) Slist
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hmul_div : (S.card : ℝ) * ((n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B) / (S.card : ℝ)) =
      (S.card : ℝ) * (n : ℝ) - ((ℓ : ℝ) * (n : ℝ) + ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B) := by
    field_simp
  linarith

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
