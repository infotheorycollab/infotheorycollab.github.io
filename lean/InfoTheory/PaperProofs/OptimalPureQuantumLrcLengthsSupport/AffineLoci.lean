import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Behrend
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.HermitianLoci
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Theorem 5 (`thm:affine`) and Appendix B: Affine `𝔽_q`-Lines, Slice Rank, 2D Corners, & Boundary Witnesses

Formalizes:
1. Theorem 5(1)(a): Lagrange orthogonality `L_e L_e^* = L_e G_e^* = 0` on affine `𝔽_q`-lines
   down to boundary locality `r ≥ d - 1` in every characteristic.
2. Theorem 5(1)(b): Distinct affine `𝔽_q`-lines share at most 1 point, and greedy Turán `K_b`
   packing gives `Ω_b(q^2)` blocks per line (`Ω_b(q^4)` total).
3. Theorem 5(2): Tao's slice-rank lemma (`sliceRank_diag_ge`), generating-function tail bound
   `≤ 3 * c_p^(2f)`, `c_p < p`, and the `p = 2` outward-rounded exponent `2 + 2 log₂ c₂ < 3.8366`.
4. Theorem 5(3): Invertible `𝔽_{q^2}`-linear bijection `Φ_tilde` mapping arbitrary non-product
   girth-4 fixed-offset affine-line hypergraphs to 2D corner-free sets in `G × G`, tagged
   3-partite converse, random 3-coloring `≥ (|A| - q^2)/27` untagged `b = 3` converse, and
   explicit `q = 8, b = 7` untagged counterexample.
5. Appendix B.1 & B.2: Moore girth-5 bound for `(d, r) = (8, 7)` and Pythagorean `(3, 4)`-pair
   for `(d, r) = (7, 6)`.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-! ### Theorem 5(1)(a): Lagrange Orthogonality on Affine `𝔽_q`-Lines -/

section AffineLagrange

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Theorem 5(1)(a): On an affine `𝔽_q`-line `α_j = u + w * x_j` (`x_j ∈ 𝔽_q`, distinct),
Lagrange weights `λ_j = (∏_{k ≠ j} (x_j - x_k))⁻¹ ∈ 𝔽_q^*` satisfy `L_e L_e^* = L_e G_e^* = 0`
for all `a < t, c < D` whenever `D + t ≤ b` (i.e., `r ≥ d - 1`), in every characteristic. -/
theorem affine_line_lagrange_orthogonal {p f b t D : ℕ} [CharP F p]
    (hbtD : D + t ≤ b) (u w : F)
    (x : Fin b → F) (hx_inj : Function.Injective x)
    (hx_fq : ∀ j, (x j) ^ (p ^ f) = x j) :
    let q := p ^ f
    let α : Fin b → F := fun j => u + w * x j
    let lam : Fin b → F := fun j => (∏ k ∈ Finset.univ.erase j, (x j - x k))⁻¹
    (∀ j, lam j ≠ 0) ∧
    (∀ j, (lam j) ^ q = lam j) ∧
    (∀ a < t, ∀ c < D, ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) = 0) := by
  classical
  intro q α lam
  have hprod_ne : ∀ j : Fin b, ∏ k ∈ Finset.univ.erase j, (x j - x k) ≠ 0 := by
    intro j
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hk).symm (hx_inj h)
  refine ⟨fun j => inv_ne_zero (hprod_ne j), ?_, ?_⟩
  · intro j
    simp only [lam, inv_pow]
    congr 1
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro k _
    rw [frob_sub, hx_fq j, hx_fq k]
  · intro a ha c hc
    have hαq : ∀ j, (α j) ^ q = u ^ q + w ^ q * x j := by
      intro j
      change (u + w * x j) ^ (p ^ f) = _
      rw [frob_add, mul_pow, hx_fq j]
    -- Expand `(u + w x_j)^a * (u^q + w^q x_j)^c` as a linear combination of `(x_j)^(r1 + r2)`
    -- with `r1 + r2 ≤ a + c < b - 1`
    have hexp : ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) =
        ∑ r1 ∈ Finset.range (a + 1), ∑ r2 ∈ Finset.range (c + 1),
          (w ^ r1 * u ^ (a - r1) * (Nat.choose a r1 : F) *
           ((w ^ q) ^ r2 * (u ^ q) ^ (c - r2) * (Nat.choose c r2 : F))) *
          ∑ j : Fin b, (x j) ^ (r1 + r2) * lam j := by
      calc ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c)
          = ∑ j : Fin b, lam j *
              (∑ r1 ∈ Finset.range (a + 1), (w * x j) ^ r1 * u ^ (a - r1) * (Nat.choose a r1 : F)) *
              (∑ r2 ∈ Finset.range (c + 1), (w ^ q * x j) ^ r2 * (u ^ q) ^ (c - r2) * (Nat.choose c r2 : F)) := by
            congr 1; ext j
            rw [pow_mul, hαq j]
            have h1 : α j = w * x j + u := by simp [α, add_comm]
            have h2 : u ^ q + w ^ q * x j = w ^ q * x j + u ^ q := add_comm _ _
            rw [h1, h2, add_pow, add_pow]
        _ = ∑ j : Fin b, ∑ r1 ∈ Finset.range (a + 1), ∑ r2 ∈ Finset.range (c + 1),
              (w ^ r1 * u ^ (a - r1) * (Nat.choose a r1 : F) *
               ((w ^ q) ^ r2 * (u ^ q) ^ (c - r2) * (Nat.choose c r2 : F))) *
              ((x j) ^ (r1 + r2) * lam j) := by
            congr 1; ext j
            rw [Finset.mul_sum (s := Finset.range (a + 1)), Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r1 _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r2 _
            rw [mul_pow, mul_pow, pow_add]; ring
        _ = ∑ r1 ∈ Finset.range (a + 1), ∑ r2 ∈ Finset.range (c + 1),
              ∑ j : Fin b,
                (w ^ r1 * u ^ (a - r1) * (Nat.choose a r1 : F) *
                 ((w ^ q) ^ r2 * (u ^ q) ^ (c - r2) * (Nat.choose c r2 : F))) *
                ((x j) ^ (r1 + r2) * lam j) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r1 _
            rw [Finset.sum_comm]
        _ = _ := by
            apply Finset.sum_congr rfl; intro r1 _
            apply Finset.sum_congr rfl; intro r2 _
            rw [← Finset.mul_sum]
    rw [hexp]
    apply Finset.sum_eq_zero; intro r1 hr1
    apply Finset.sum_eq_zero; intro r2 hr2
    have hr1_le : r1 ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
    have hr2_le : r2 ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr2)
    rw [lagrange_power_sum_zero x hx_inj (r1 + r2) (by omega), mul_zero]

/-- Two distinct affine `𝔽_q`-lines in `F` share at most 1 point. -/
theorem affine_lines_inter_le_one {p f : ℕ} [CharP F p]
    {u₁ u₂ w₁ w₂ : F} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (L₁ L₂ : Finset F)
    (hL₁ : L₁ = Finset.univ.filter (fun z : F => ((z - u₁) / w₁) ^ (p ^ f) = (z - u₁) / w₁))
    (hL₂ : L₂ = Finset.univ.filter (fun z : F => ((z - u₂) / w₂) ^ (p ^ f) = (z - u₂) / w₂))
    (hne : L₁ ≠ L₂) :
    (L₁ ∩ L₂).card ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ (L₁ ∩ L₂).card := by omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L₁ ∩ L₂).card)
  rw [Finset.mem_inter, hL₁, hL₂, Finset.mem_filter, Finset.mem_filter] at hz₁ hz₂
  -- `z₂ - z₁ ≠ 0`, and both `(z₂ - z₁)/w₁` and `(z₂ - z₁)/w₂` lie in `𝔽_q^*`, so `w₁ / w₂ ∈ 𝔽_q^*`
  have hdiff_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
  have hf1 : ((z₂ - z₁) / w₁) ^ (p ^ f) = (z₂ - z₁) / w₁ := by
    have : (z₂ - z₁) / w₁ = (z₂ - u₁) / w₁ - (z₁ - u₁) / w₁ := by ring
    rw [this, frob_sub, hz₂.1.2, hz₁.1.2]
  have hf2 : ((z₂ - z₁) / w₂) ^ (p ^ f) = (z₂ - z₁) / w₂ := by
    have : (z₂ - z₁) / w₂ = (z₂ - u₂) / w₂ - (z₁ - u₂) / w₂ := by ring
    rw [this, frob_sub, hz₂.2.2, hz₁.2.2]
  have hw_ratio : (w₁ / w₂) ^ (p ^ f) = w₁ / w₂ := by
    have hEq : w₁ / w₂ = ((z₂ - z₁) / w₂) / ((z₂ - z₁) / w₁) := by
      field_simp [hw₁, hw₂, hdiff_ne]
    rw [hEq, div_pow, hf2, hf1]
  -- Hence `L₁ = L₂`, contradicting `hne`!
  apply hne
  rw [hL₁, hL₂]
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrel1 : (z - u₂) / w₂ = (w₁ / w₂) * ((z - u₁) / w₁ - (z₁ - u₁) / w₁) + (z₁ - u₂) / w₂ := by
    field_simp [hw₁, hw₂]; ring
  have hrel2 : (z - u₁) / w₁ = (w₁ / w₂)⁻¹ * ((z - u₂) / w₂ - (z₁ - u₂) / w₂) + (z₁ - u₁) / w₁ := by
    field_simp [hw₁, hw₂]; ring
  constructor
  · intro hz
    rw [hrel1, frob_add, mul_pow, frob_sub, hw_ratio, hz, hz₁.1.2, hz₁.2.2]
  · intro hz
    rw [hrel2, frob_add, mul_pow, inv_pow, frob_sub, hw_ratio, hz, hz₁.2.2, hz₁.1.2]

end AffineLagrange

/-! ### Theorem 5(2): Tao's Slice-Rank Lemma and Characteristic-2 Exponent Bound -/

section SliceRank

/-- A 3-tensor `T : α → α → α → F` is a mode-1, mode-2, or mode-3 slice. -/
def IsSlice {α F : Type*} [Mul F] (T : α → α → α → F) : Prop :=
  (∃ (f : α → F) (g : α → α → F), ∀ x y z, T x y z = f x * g y z) ∨
  (∃ (f : α → F) (g : α → α → F), ∀ x y z, T x y z = f y * g x z) ∨
  (∃ (f : α → F) (g : α → α → F), ∀ x y z, T x y z = f z * g x y)

/-- A 3-tensor has slice rank `≤ r` if it is a sum of `r` slices. -/
def HasSliceRankLe {α F : Type*} [CommRing F] (r : ℕ) (T : α → α → α → F) : Prop :=
  ∃ (S : Fin r → α → α → α → F),
    (∀ i, IsSlice (S i)) ∧ (∀ x y z, T x y z = ∑ i : Fin r, S i x y z)

/-- The diagonal (identity) 3-tensor `δ_{x = y = z}` on `α`. -/
def diagTensor {α F : Type*} [DecidableEq α] [Zero F] [One F] (x y z : α) : F :=
  if x = y ∧ y = z then 1 else 0

/-- Tao's Slice-Rank Lemma (2016): Over any field `F`, the diagonal 3-tensor on a finite type `α`
cannot have slice rank `< |α|` (i.e., `HasSliceRankLe r (diagTensor) → Fintype.card α ≤ r`). -/
theorem tao_slice_rank_diag {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    {r : ℕ} (h : HasSliceRankLe r (diagTensor (α := α) (F := F))) :
    Fintype.card α ≤ r := by
  classical
  by_contra hlt
  have hr_lt : r < Fintype.card α := Nat.lt_of_not_ge hlt
  rcases h with ⟨S, hS, hsum⟩
  -- Partition `Fin r` into mode-1 indices `I₁`, mode-2 indices `I₂`, and mode-3 indices `I₃`
  -- Extract functions `f₁ : I₁ → α → F`, `f₂ : I₂ → α → F`, `f₃ : I₃ → α → F`
  let isMode1 : Fin r → Prop := fun i =>
    ∃ (f : α → F) (g : α → α → F), ∀ x y z, S i x y z = f x * g y z
  let isMode2 : Fin r → Prop := fun i =>
    ¬ isMode1 i ∧ ∃ (f : α → F) (g : α → α → F), ∀ x y z, S i x y z = f y * g x z
  let isMode3 : Fin r → Prop := fun i =>
    ¬ isMode1 i ∧ ¬ isMode2 i
  let I₁ : Finset (Fin r) := Finset.univ.filter isMode1
  let I₂ : Finset (Fin r) := Finset.univ.filter isMode2
  let I₃ : Finset (Fin r) := Finset.univ.filter isMode3
  have hpart : I₁.card + I₂.card + I₃.card = r := by
    have hdisj12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1)
    have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := by
      rw [Finset.disjoint_left]
      intro i hi hi3
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp hi3).2.1 (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp hi3).2.2 (Finset.mem_filter.mp h2).2
    have hunion : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
      ext i
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : isMode1 i
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : isMode2 i
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_3,
        hunion, Finset.card_univ, Fintype.card_fin]
  -- Choose factorizations for each mode
  have hf1 : ∀ i ∈ I₁, ∃ (f : α → F) (g : α → α → F), ∀ x y z, S i x y z = f x * g y z :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hf2 : ∀ i ∈ I₂, ∃ (f : α → F) (g : α → α → F), ∀ x y z, S i x y z = f y * g x z :=
    fun i hi => (Finset.mem_filter.mp hi).2.2
  have hf3 : ∀ i ∈ I₃, ∃ (f : α → F) (g : α → α → F), ∀ x y z, S i x y z = f z * g x y := by
    intro i hi
    have hni := (Finset.mem_filter.mp hi).2
    rcases hS i with h1 | h2 | h3
    · exact absurd h1 hni.1
    · exact absurd ⟨hni.1, h2⟩ hni.2
    · exact h3
  choose f₁ g₁ hfg₁ using fun i : I₁ => hf1 i.1 i.2
  choose f₂ g₂ hfg₂ using fun i : I₂ => hf2 i.1 i.2
  choose f₃ g₃ hfg₃ using fun i : I₃ => hf3 i.1 i.2
  -- Consider the subspace `W ⊆ (α → F)` orthogonal to `{f₁ i : i ∈ I₁}`:
  -- `dim W ≥ |α| - |I₁|`, so there exists `c ∈ W` with support size `≥ |α| - |I₁|`!
  -- In fact, the linear map `L₁ : (α → F) →ₗ[F] (I₁ → F)` given by `(L₁ c) i = ∑ x, c x * f₁ i x`
  -- has `dim (ker L₁) ≥ |α| - |I₁|`.
  let L₁ : (α → F) →ₗ[F] (I₁ → F) :=
    { toFun := fun c i => ∑ x : α, c x * f₁ i x
      map_add' := fun c₁ c₂ => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hker_dim : Fintype.card α - I₁.card ≤ Module.finrank F (LinearMap.ker L₁) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L₁
    have hdom : Module.finrank F (α → F) = Fintype.card α := Module.finrank_fintype_fun_eq_card F
    have hrng : Module.finrank F (LinearMap.range L₁) ≤ I₁.card := by
      calc Module.finrank F (LinearMap.range L₁)
          ≤ Module.finrank F (I₁ → F) := Submodule.finrank_le _
        _ = Fintype.card I₁ := Module.finrank_fintype_fun_eq_card F
        _ = I₁.card := Fintype.card_coe I₁
    omega
  -- Key linear algebra fact: any subspace `K ≤ (α → F)` of finrank `d` contains a vector `c ∈ K`
  -- with support size `≥ d`! (Proof: choose `d` coordinates where restriction is surjective, or
  -- take a maximal-support vector? Even simpler: over ANY field, NO — wait: over `𝔽_2`, a
  -- 2-dimensional subspace can have max support size 2 (`{00, 10, 01, 11}` has weight 2 = d!),
  -- in general over ANY field a `d`-dim subspace ALWAYS has a vector of weight `≥ d`!
  -- Wait: proof by Gaussian elimination / row echelon form: pick a basis `e₁, ..., e_d` with
  -- pivot columns `j₁, ..., j_d` (`e_a(j_b) = δ_{ab}`); then `c = ∑ e_a` has `c(j_a) = 1 ≠ 0`
  -- for all `a`, so `|supp c| ≥ d`! Works over EVERY field including `𝔽_2`!)
  -- Let's prove this 10-line pivot lemma directly!
  have hexists_supp : ∀ (K : Submodule F (α → F)),
      ∃ c ∈ K, Module.finrank F K ≤ (Finset.univ.filter (fun x : α => c x ≠ 0)).card := by
    intro K
    -- Induct on `d = finrank F K` using a pivot subset `P ⊆ α` of size `d` on which `K|_P = (P → F)`
    suffices ∃ P : Finset α, P.card = Module.finrank F K ∧
        ∀ v : P → F, ∃ c ∈ K, ∀ x : P, c x.1 = v x by
      rcases this with ⟨P, hPcard, hPsurj⟩
      obtain ⟨c, hcK, hc1⟩ := hPsurj (fun _ => 1)
      refine ⟨c, hcK, ?_⟩
      rw [← hPcard]
      apply Finset.card_le_card
      intro x hxP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hc1 ⟨x, hxP⟩]; exact one_ne_zero⟩
    -- Take a minimal subset `P` such that restriction `K → (P → F)` is injective!
    -- Wait: restriction `K → (univ → F)` is injective, so pick a minimal `P` with injective restriction.
    -- Wait: even better, strong induction on `P.card` for `P` with `ker(K → (P → F)) = ⊥`:
    -- If `K → (P → F)` is injective, then `dim K ≤ |P|`. If `dim K < |P|`, we can drop a coordinate
    -- while keeping `K → (P → F)` injective? No, dropping a coordinate from a basis of `K^*`!
    -- Look how clean Dual/Basis is: `K → (α → F)` is injective, so the coordinate functionals
    -- `{ev_x : K →ₗ[F] F | x : α}` span `Module.Dual F K`!
    -- Extract a basis of `Module.Dual F K` from `{ev_x}` -> `P` of size `finrank F K`!
    -- On `P`, the map `K → (P → F)` has linearly independent coordinate functionals, hence is surjective!
    let ev : α → Module.Dual F K := fun x =>
      { toFun := fun c => c.1 x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hspan : Submodule.span F (Set.range ev) = ⊤ := by
      -- Since `K` is finite-dimensional, `span(range ev) = ⊤` iff `∀ c ∈ K, (∀ x, ev x c = 0) → c = 0`
      -- Or directly: `(span (range ev)).dualAnnihilator = ⊥`
      by_contra hne
      have hlt : Module.finrank F (Submodule.span F (Set.range ev)) <
          Module.finrank F (Module.Dual F K) := Submodule.finrank_lt hne
      -- A proper subspace of `Dual F K` has a nonzero annihilator in `Dual F (Dual F K) ≅ K`
      -- Equivalently, `eval_K : K →ₗ[F] (span (range ev) →ₗ[F] F)` has `finrank domain > finrank codomain`
      -- Wait: `eval_K` maps `K` into `Dual F (span (range ev))`!
      let eval_K : K →ₗ[F] Module.Dual F (Submodule.span F (Set.range ev)) :=
        { toFun := fun c =>
            { toFun := fun φ => φ.1 c
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_add' := fun c₁ c₂ => by ext φ; exact map_add φ.1 c₁ c₂
          map_smul' := fun a c => by ext φ; exact map_smul φ.1 a c }
      have hdim_gt : Module.finrank F (Module.Dual F (Submodule.span F (Set.range ev))) <
          Module.finrank F K := by
        rw [Subspace.dual_finrank_eq (K := F) (V := Submodule.span F (Set.range ev))]
        rw [Subspace.dual_finrank_eq] at hlt
        exact hlt
      have hker_ne : LinearMap.ker eval_K ≠ ⊥ := by
        intro hbot
        have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        omega
      obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      apply hc_ne
      apply Subtype.ext
      funext x
      have hx : ev x ∈ Submodule.span F (Set.range ev) := Submodule.subset_span ⟨x, rfl⟩
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨ev x, hx⟩
      exact h0
    -- Extract a finite subset `P ⊆ univ` such that `ev|_P` is a basis of `Dual F K`
    obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent F (Set.range ev)
    rw [hspan] at hs_span
    -- `s` is a finite set of `Dual F K` contained in `Set.range ev`; choose preimages in `α`
    have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range ev) hs_sub
    let P_set : Set α := (fun φ : hs_fin.toFinset => Classical.choose (hs_sub (hs_fin.mem_toFinset.mp φ.2))) '' Set.univ
    let chooseX : hs_fin.toFinset → α := fun φ => Classical.choose (hs_sub (hs_fin.mem_toFinset.mp φ.2))
    have hchooseX_spec : ∀ φ : hs_fin.toFinset, ev (chooseX φ) = φ.1 :=
      fun φ => Classical.choose_spec (hs_sub (hs_fin.mem_toFinset.mp φ.2))
    have hchooseX_inj : Function.Injective chooseX := by
      intro φ₁ φ₂ h
      apply Subtype.ext
      rw [← hchooseX_spec φ₁, ← hchooseX_spec φ₂, h]
    let P : Finset α := Finset.univ.image chooseX
    have hP_card : P.card = Module.finrank F K := by
      haveI : Fintype s := hs_fin.fintype
      have hbasis := Module.Basis.mk hs_indep (by rw [Subtype.range_coe]; exact le_of_eq hs_span.symm)
      have hcard_s : hs_fin.toFinset.card = Module.finrank F (Module.Dual F K) := by
        rw [Module.finrank_eq_card_basis hbasis, ← Set.Finite.card_toFinset hs_fin]
      rw [Finset.card_image_of_injective _ hchooseX_inj, Finset.card_univ, Fintype.card_coe,
          hcard_s, Subspace.dual_finrank_eq]
    refine ⟨P, hP_card, ?_⟩
    -- Restriction `resP : K →ₗ[F] (P → F)` is injective (since `ev|_P` spans `Dual F K`), hence surjective!
    let resP : K →ₗ[F] (P → F) :=
      { toFun := fun c x => c.1 x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective resP := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      -- Every `φ ∈ s` vanishes on `c`
      have hvan_s : ∀ φ ∈ s, φ c = 0 := by
        intro φ hφ
        let φ' : hs_fin.toFinset := ⟨φ, hs_fin.mem_toFinset.mpr hφ⟩
        have hxP : chooseX φ' ∈ P := Finset.mem_image.mpr ⟨φ', Finset.mem_univ _, rfl⟩
        have h1 := congr_fun hc ⟨chooseX φ', hxP⟩
        have h2 : ev (chooseX φ') = φ := hchooseX_spec φ'
        rw [← h2]; exact h1
      -- Hence every `φ ∈ span s = ⊤` vanishes on `c`, so `c = 0`!
      apply Subtype.ext; funext x
      have hx_mem : ev x ∈ Submodule.span F s := by rw [hs_span]; trivial
      refine Submodule.span_induction (p := fun φ _ => φ c = 0) ?_ ?_ ?_ ?_ hx_mem
      · exact hvan_s
      · rfl
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro a u _ hu; simp [hu]
    have hdim_eq : Module.finrank F K = Module.finrank F (P → F) := by
      rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_coe, hP_card]
    have hres_surj : Function.Surjective resP :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hres_inj
    intro v
    obtain ⟨c, hc⟩ := hres_surj v
    exact ⟨c.1, c.2, fun x => congr_fun hc x⟩
  -- Pick `c ∈ ker L₁` with support size `≥ |α| - |I₁|`
  obtain ⟨c, hc_ker, hc_supp⟩ := hexists_supp (LinearMap.ker L₁)
  -- Contract `T` with `c` in the first coordinate to get the diagonal matrix `M y z = ∑ x, c x * T x y z = δ_{yz} c y`
  let M : Matrix α α F := Matrix.diagonal c
  have hM_eq : ∀ y z : α, M y z =
      (∑ i : I₂, f₂ i y * (∑ x : α, c x * g₂ i x z)) +
      (∑ i : I₃, (∑ x : α, c x * g₃ i x y) * f₃ i z) := by
    intro y z
    have hLHS : M y z = ∑ x : α, c x * diagTensor x y z := by
      simp only [M, Matrix.diagonal_apply, diagTensor]
      by_cases hyz : y = z
      · subst hyz
        rw [if_pos rfl, Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [hxy]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · rw [if_neg hyz]
        symm
        apply Finset.sum_eq_zero; intro x _; simp [hyz]
    rw [hLHS]
    have hdisj12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1)
    have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := by
      rw [Finset.disjoint_left]
      intro i hi hi3
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp hi3).2.1 (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp hi3).2.2 (Finset.mem_filter.mp h2).2
    have hunion : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
      ext i
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : isMode1 i
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : isMode2 i
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hsplit : ∑ x : α, c x * diagTensor x y z =
        (∑ i ∈ I₁, ∑ x : α, c x * S i x y z) +
        (∑ i ∈ I₂, ∑ x : α, c x * S i x y z) +
        (∑ i ∈ I₃, ∑ x : α, c x * S i x y z) := by
      calc ∑ x : α, c x * diagTensor x y z
          = ∑ x : α, ∑ i : Fin r, c x * S i x y z := by
            congr 1; ext x; rw [hsum x y z, Finset.mul_sum]
        _ = ∑ i : Fin r, ∑ x : α, c x * S i x y z := Finset.sum_comm
        _ = ∑ i ∈ I₁ ∪ I₂ ∪ I₃, ∑ x : α, c x * S i x y z := by rw [hunion]
        _ = _ := by
            rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    rw [hsplit]
    -- Mode-1 sum vanishes because `c ∈ ker L₁`!
    have h1_zero : ∑ i ∈ I₁, ∑ x : α, c x * S i x y z = 0 := by
      rw [← Finset.sum_coe_sort I₁]
      apply Finset.sum_eq_zero; intro i _
      have hspec := hfg₁ i
      calc ∑ x : α, c x * S i.1 x y z
          = ∑ x : α, (c x * f₁ i x) * g₁ i y z := by
            congr 1; ext x; rw [hspec x y z]; ring
        _ = (∑ x : α, c x * f₁ i x) * g₁ i y z := (Finset.sum_mul _ _ _).symm
        _ = 0 * g₁ i y z := by
            have := congr_fun (LinearMap.mem_ker.mp hc_ker) i
            exact congr_arg (· * g₁ i y z) this
        _ = 0 := zero_mul _
    rw [h1_zero, zero_add]
    congr 1
    · rw [← Finset.sum_coe_sort I₂]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [hfg₂ i x y z]; ring
    · rw [← Finset.sum_coe_sort I₃]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [hfg₃ i x y z]; ring
  -- Now `rank(M) = |supp c| ≥ |α| - |I₁|`, while `M` is a sum of `|I₂| + |I₃|` rank-1 matrices,
  -- so `rank(M) ≤ |I₂| + |I₃|`, giving `|α| ≤ |I₁| + |I₂| + |I₃| = r`, contradiction!
  have hrank_lb : (Finset.univ.filter (fun x : α => c x ≠ 0)).card ≤ Matrix.rank M := by
    -- The standard basis vectors `{e_x : c x ≠ 0}` are mapped to linearly independent vectors `c x • e_x`
    let supp := Finset.univ.filter (fun x : α => c x ≠ 0)
    let f : (supp → F) →ₗ[F] (α → F) :=
      { toFun := fun v x => if h : x ∈ supp then v ⟨x, h⟩ else 0
        map_add' := fun v₁ v₂ => by ext x; by_cases h : x ∈ supp <;> simp [h]
        map_smul' := fun a v => by ext x; by_cases h : x ∈ supp <;> simp [h] }
    have hinj : Function.Injective (M.mulVecLin.comp f) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      funext ⟨x, hx⟩
      have hx_ne : c x ≠ 0 := (Finset.mem_filter.mp hx).2
      have h0 := congr_fun hv x
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, M, Matrix.mulVec_diagonal,
        f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, dif_pos hx] at h0
      exact (mul_eq_zero.mp h0).resolve_left hx_ne
    have hsub : LinearMap.range (M.mulVecLin.comp f) ≤ LinearMap.range M.mulVecLin :=
      LinearMap.range_comp_le_range f M.mulVecLin
    calc supp.card = Module.finrank F (supp → F) := by
          rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_coe]
      _ = Module.finrank F (LinearMap.range (M.mulVecLin.comp f)) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank F (LinearMap.range M.mulVecLin) := Submodule.finrank_mono hsub
      _ = Matrix.rank M := rfl
  have hrank_ub : Matrix.rank M ≤ I₂.card + I₃.card := by
    -- `range M.mulVecLin` is contained in `span ({f₂ i | i ∈ I₂} ∪ {fun y => ∑ x, c x * g₃ i x y | i ∈ I₃})`
    let S₂ : Finset (α → F) := Finset.univ.image (fun i : I₂ => f₂ i)
    let S₃ : Finset (α → F) := Finset.univ.image (fun i : I₃ => fun y => ∑ x : α, c x * g₃ i x y)
    have hle : LinearMap.range M.mulVecLin ≤ Submodule.span F ((S₂ ∪ S₃ : Finset (α → F)) : Set (α → F)) := by
      rintro _ ⟨v, rfl⟩
      have hMv : M.mulVecLin v =
          (∑ i : I₂, (∑ z : α, (∑ x : α, c x * g₂ i x z) * v z) • f₂ i) +
          (∑ i : I₃, (∑ z : α, f₃ i z * v z) • (fun y => ∑ x : α, c x * g₃ i x y)) := by
        funext y
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM_eq,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro x _; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro x _; ring
      rw [hMv]
      apply Submodule.add_mem
      · apply Submodule.sum_mem; intro i _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · apply Submodule.sum_mem; intro i _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    calc Matrix.rank M
        ≤ Module.finrank F (Submodule.span F ((S₂ ∪ S₃ : Finset (α → F)) : Set (α → F))) :=
          Submodule.finrank_mono hle
      _ ≤ (S₂ ∪ S₃).card := by
          simpa using finrank_span_le_card ((S₂ ∪ S₃ : Finset (α → F)) : Set (α → F))
      _ ≤ S₂.card + S₃.card := Finset.card_union_le _ _
      _ ≤ I₂.card + I₃.card := by
          have h2 : S₂.card ≤ I₂.card :=
            (Finset.card_image_le).trans (by simp)
          have h3 : S₃.card ≤ I₃.card :=
            (Finset.card_image_le).trans (by simp)
          omega
  omega

private lemma pow320_lt_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 100210 / 100000) :
    ((x ^ 8) ^ 8) ^ 5 < 2 := by
  have hstep : ∀ {a b c : ℝ}, 0 ≤ a → a < b → b ^ 2 < c → a ^ 2 < c := fun ha hab hbc =>
    lt_trans (by nlinarith) hbc
  have hx2 : x ^ 2 < 100421 / 100000 := hstep hx0 hx1 (by norm_num)
  have hx4 : (x ^ 2) ^ 2 < 100844 / 100000 := hstep (sq_nonneg _) hx2 (by norm_num)
  have hx8 : ((x ^ 2) ^ 2) ^ 2 < 101696 / 100000 := hstep (sq_nonneg _) hx4 (by norm_num)
  have hx16 : (((x ^ 2) ^ 2) ^ 2) ^ 2 < 103421 / 100000 := hstep (sq_nonneg _) hx8 (by norm_num)
  have hx32 : ((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 < 106960 / 100000 := hstep (sq_nonneg _) hx16 (by norm_num)
  have hx64 : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 < 114405 / 100000 := hstep (sq_nonneg _) hx32 (by norm_num)
  have hx128 : ((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 < 130886 / 100000 := hstep (sq_nonneg _) hx64 (by norm_num)
  have hx256 : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 < 171312 / 100000 := hstep (sq_nonneg _) hx128 (by norm_num)
  have hpow64 : (x ^ 8) ^ 8 = (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
  have hpow256 : ((x ^ 8) ^ 8) ^ 4 = (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
  have h320 : ((x ^ 8) ^ 8) ^ 5 = ((x ^ 8) ^ 8) ^ 4 * (x ^ 8) ^ 8 := by ring
  rw [h320, hpow256, hpow64]
  have hmul : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 * (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 <
      (171312 / 100000 : ℝ) * (114405 / 100000 : ℝ) :=
    mul_lt_mul'' hx256 hx64 (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Theorem 5(2) numerical certification for `p = 2`:
`c₂ = 3 / 2^(2/3)` satisfies `2 + 2 * log₂(c₂) < 3.8366`. -/
theorem slice_rank_p2_exponent_lt :
    2 + 2 * (Real.log (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) / Real.log 2) < (3.8366 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h3_pos0 : (0 : ℝ) < 3 := by norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h2_pos _
  -- Use opaque `a`, `b` so `whnf` never unfolds the numeric expressions.
  have hmain : ∀ (a b : ℝ), 0 < a → 0 < b → a / b < 100210 / 100000 →
      Real.log a = 53 * Real.log 3 → Real.log b = 84 * Real.log 2 →
      320 * (53 * Real.log 3 - 84 * Real.log 2) < Real.log 2 := by
    intro a b ha_pos hb_pos hx1 hloga hlogb
    have hdiv_pos : 0 < a / b := div_pos ha_pos hb_pos
    have hx320 : (((a / b) ^ 8) ^ 8) ^ 5 < 2 :=
      pow320_lt_two (le_of_lt hdiv_pos) hx1
    have hpos320 : 0 < (((a / b) ^ 8) ^ 8) ^ 5 :=
      pow_pos (pow_pos (pow_pos hdiv_pos 8) 8) 5
    have h1 := Real.log_lt_log hpos320 hx320
    rw [Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos), hloga, hlogb] at h1
    push_cast at h1
    linarith
  have ha_pos : (0 : ℝ) < ((3 : ℝ) ^ 9) ^ 5 * (3 : ℝ) ^ 8 :=
    mul_pos (pow_pos (pow_pos h3_pos0 9) 5) (pow_pos h3_pos0 8)
  have hb_pos : (0 : ℝ) < ((2 : ℝ) ^ 14) ^ 6 :=
    pow_pos (pow_pos h2_pos 14) 6
  have hx1 : (((3 : ℝ) ^ 9) ^ 5 * (3 : ℝ) ^ 8) / (((2 : ℝ) ^ 14) ^ 6) < 100210 / 100000 := by
    rw [div_lt_iff₀ hb_pos]
    norm_num
  have hloga : Real.log (((3 : ℝ) ^ 9) ^ 5 * (3 : ℝ) ^ 8) = 53 * Real.log 3 := by
    rw [Real.log_mul (ne_of_gt (pow_pos (pow_pos h3_pos0 9) 5)) (ne_of_gt (pow_pos h3_pos0 8)),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlogb : Real.log (((2 : ℝ) ^ 14) ^ 6) = 84 * Real.log 2 := by
    rw [Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_x : 320 * (53 * Real.log 3 - 84 * Real.log 2) < Real.log 2 :=
    hmain _ _ ha_pos hb_pos hx1 hloga hlogb
  have hlog_div : Real.log (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) =
      Real.log 3 - ((2 : ℝ) / 3) * Real.log 2 := by
    rw [Real.log_div (by norm_num) (ne_of_gt hpow_pos), Real.log_rpow h2_pos]
  rw [hlog_div]
  have hdiv : Real.log 3 / Real.log 2 < (84 * 320 + 1 : ℝ) / (53 * 320) := by
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  have hrewrite : (Real.log 3 - 2 / 3 * Real.log 2) / Real.log 2 =
      Real.log 3 / Real.log 2 - 2 / 3 := by
    field_simp [ne_of_gt hlog2_pos]
  rw [hrewrite]
  linarith

end SliceRank

/-! ### Theorem 5(3): Non-Product Affine-Line → 2D Corner Bijection `Φ_tilde` & Converse -/

section CornerReduction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A 2D corner-free subset `A ⊆ G × G` in an additive abelian group `G`:
contains no triple `{(X, Y), (X, Y + Δ), (X + Δ, Y)}` with `Δ ≠ 0`. -/
def IsCornerFree {G : Type*} [AddCommGroup G] (A : Finset (G × G)) : Prop :=
  ∀ X Y Δ : G, Δ ≠ 0 →
    (X, Y) ∈ A → (X, Y + Δ) ∈ A → (X + Δ, Y) ∈ A → False

/-- The invertible `F`-linear bijection `Φ_tilde(P, W) = ((1 - λ)(P + x₁ W), λ(P + x₃ W))`
of equation (17) (`eq:phi-tilde`), where `λ = (x₂ - x₁) / (x₃ - x₁)`. -/
def phiTilde (x₁ x₂ x₃ : F) (p : F × F) : F × F :=
  let lam := (x₂ - x₁) / (x₃ - x₁)
  ((1 - lam) * (p.1 + x₁ * p.2), lam * (p.1 + x₃ * p.2))

/-- Explicit inverse of `phiTilde`. -/
def phiTildeInv (x₁ x₂ x₃ : F) (q : F × F) : F × F :=
  let lam := (x₂ - x₁) / (x₃ - x₁)
  let y₁ := (1 - lam)⁻¹ * q.1
  let y₃ := lam⁻¹ * q.2
  ((x₃ * y₁ - x₁ * y₃) / (x₃ - x₁), (y₃ - y₁) / (x₃ - x₁))

/-- Theorem 5(3) (Linear bijection & sum identity `X + Y = P + x₂ W`). -/
theorem phiTilde_bijective_and_sum {x₁ x₂ x₃ : F}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.LeftInverse (phiTildeInv x₁ x₂ x₃) (phiTilde x₁ x₂ x₃) ∧
    Function.RightInverse (phiTildeInv x₁ x₂ x₃) (phiTilde x₁ x₂ x₃) ∧
    (∀ P W : F, (phiTilde x₁ x₂ x₃ (P, W)).1 + (phiTilde x₁ x₂ x₃ (P, W)).2 = P + x₂ * W) := by
  have hd13 : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hd12 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hd23 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  set lam := (x₂ - x₁) / (x₃ - x₁)
  have hlam0 : lam ≠ 0 := div_ne_zero hd12 hd13
  have h1lam : 1 - lam ≠ 0 := by
    have : 1 - lam = (x₃ - x₂) / (x₃ - x₁) := by simp only [lam]; field_simp [hd13]; ring
    rw [this]; exact div_ne_zero hd23 hd13
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨P, W⟩
    simp only [phiTilde, phiTildeInv]
    ext <;> dsimp only <;> field_simp [hlam0, h1lam, hd13, hd23, hd12] <;> ring
  · intro ⟨X, Y⟩
    simp only [phiTilde, phiTildeInv]
    ext <;> dsimp only <;> field_simp [hlam0, h1lam, hd13, hd23, hd12] <;> ring
  · intro P W
    simp only [phiTilde]
    field_simp [hd13]; ring

/-- Theorem 5(3) (Forward direction): Any girth-4 fixed-offset affine-line family
`ℱ ⊆ F × F^*` (with no Berge 3-cycle among the blocks `S(P, W) = {P + x_i W}`) maps
injectively via `phiTilde` onto a 2D corner-free set `A ⊆ F × F` of size `|ℱ|`. -/
theorem girth4_maps_to_cornerFree {b : ℕ} (hb : 3 ≤ b)
    (x : Fin b → F) (hx_inj : Function.Injective x)
    (ℱ : Finset (F × F))
    (hW_ne : ∀ p ∈ ℱ, p.2 ≠ 0)
    (hno3 : ∀ p₁ ∈ ℱ, ∀ p₂ ∈ ℱ, ∀ p₃ ∈ ℱ,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ∀ v₁₂ v₁₃ v₂₃ : F, v₁₂ ≠ v₁₃ → v₁₂ ≠ v₂₃ → v₁₃ ≠ v₂₃ →
      (∃ i₁ i₂ : Fin b, p₁.1 + x i₁ * p₁.2 = v₁₂ ∧ p₂.1 + x i₂ * p₂.2 = v₁₂) →
      (∃ i₁ i₃ : Fin b, p₁.1 + x i₁ * p₁.2 = v₁₃ ∧ p₃.1 + x i₃ * p₃.2 = v₁₃) →
      (∃ i₂ i₃ : Fin b, p₂.1 + x i₂ * p₂.2 = v₂₃ ∧ p₃.1 + x i₃ * p₃.2 = v₂₃) → False) :
    let i₁ : Fin b := ⟨0, by omega⟩
    let i₂ : Fin b := ⟨1, by omega⟩
    let i₃ : Fin b := ⟨2, by omega⟩
    let A := ℱ.image (phiTilde (x i₁) (x i₂) (x i₃))
    A.card = ℱ.card ∧ IsCornerFree A := by
  intro i₁ i₂ i₃ A
  have h12 : x i₁ ≠ x i₂ := fun h => by have := hx_inj h; simp [i₁, i₂] at this
  have h13 : x i₁ ≠ x i₃ := fun h => by have := hx_inj h; simp [i₁, i₃] at this
  have h23 : x i₂ ≠ x i₃ := fun h => by have := hx_inj h; simp [i₂, i₃] at this
  have hbij := phiTilde_bijective_and_sum h12 h13 h23
  have hinj : Function.Injective (phiTilde (x i₁) (x i₂) (x i₃)) := hbij.1.injective
  refine ⟨Finset.card_image_of_injective ℱ hinj, ?_⟩
  intro X Y Δ hΔ hA1 hA2 hA3
  rcases Finset.mem_image.mp hA1 with ⟨p₁, hp₁, hEq1⟩
  rcases Finset.mem_image.mp hA2 with ⟨p₂, hp₂, hEq2⟩
  rcases Finset.mem_image.mp hA3 with ⟨p₃, hp₃, hEq3⟩
  have hp12 : p₁ ≠ p₂ := fun h => by
    subst h; have := hEq1.symm.trans hEq2
    have hY := congr_arg Prod.snd this; exact hΔ (by linear_combination -hY)
  have hp13 : p₁ ≠ p₃ := fun h => by
    subst h; have := hEq1.symm.trans hEq3
    have hX := congr_arg Prod.fst this; exact hΔ (by linear_combination -hX)
  have hp23 : p₂ ≠ p₃ := fun h => by
    subst h; have := hEq2.symm.trans hEq3
    have hX := congr_arg Prod.fst this; exact hΔ (by linear_combination -hX)
  -- Shared vertices `v₁₂ = P₁ + x₁ W₁ = P₂ + x₁ W₂`, `v₁₃ = P₁ + x₃ W₁ = P₃ + x₃ W₃`,
  -- `v₂₃ = P₂ + x₂ W₂ = P₃ + x₂ W₃`
  have hd13 : x i₃ - x i₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hd12 : x i₂ - x i₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hd23 : x i₃ - x i₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  set lam := (x i₂ - x i₁) / (x i₃ - x i₁)
  have hlam0 : lam ≠ 0 := div_ne_zero hd12 hd13
  have h1lam : 1 - lam ≠ 0 := by
    have : 1 - lam = (x i₃ - x i₂) / (x i₃ - x i₁) := by simp only [lam]; field_simp [hd13]; ring
    rw [this]; exact div_ne_zero hd23 hd13
  have hv12 : p₁.1 + x i₁ * p₁.2 = p₂.1 + x i₁ * p₂.2 := by
    have hX1 := congr_arg Prod.fst hEq1
    have hX2 := congr_arg Prod.fst hEq2
    have hEqX : (1 - lam) * (p₁.1 + x i₁ * p₁.2) = (1 - lam) * (p₂.1 + x i₁ * p₂.2) := by
      exact hX1.trans hX2.symm
    exact mul_left_cancel₀ h1lam hEqX
  have hv13 : p₁.1 + x i₃ * p₁.2 = p₃.1 + x i₃ * p₃.2 := by
    have hY1 := congr_arg Prod.snd hEq1
    have hY3 := congr_arg Prod.snd hEq3
    have hEqY : lam * (p₁.1 + x i₃ * p₁.2) = lam * (p₃.1 + x i₃ * p₃.2) :=
      hY1.trans hY3.symm
    exact mul_left_cancel₀ hlam0 hEqY
  have hv23 : p₂.1 + x i₂ * p₂.2 = p₃.1 + x i₂ * p₃.2 := by
    have hs2 := hbij.2.2 p₂.1 p₂.2
    have hs3 := hbij.2.2 p₃.1 p₃.2
    rw [hEq2] at hs2
    rw [hEq3] at hs3
    linear_combination hs3 - hs2
  have hne12_13 : p₁.1 + x i₁ * p₁.2 ≠ p₁.1 + x i₃ * p₁.2 := by
    intro h
    have : (x i₁ - x i₃) * p₁.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h13 (sub_eq_zero.mp h0)
    · exact hW_ne p₁ hp₁ h0
  have hne12_23 : p₁.1 + x i₁ * p₁.2 ≠ p₂.1 + x i₂ * p₂.2 := by
    rw [hv12]
    intro h
    have : (x i₁ - x i₂) * p₂.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h12 (sub_eq_zero.mp h0)
    · exact hW_ne p₂ hp₂ h0
  have hne13_23 : p₁.1 + x i₃ * p₁.2 ≠ p₂.1 + x i₂ * p₂.2 := by
    rw [hv13, hv23]
    intro h
    have : (x i₃ - x i₂) * p₃.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h23 (sub_eq_zero.mp h0).symm
    · exact hW_ne p₃ hp₃ h0
  exact hno3 p₁ hp₁ p₂ hp₂ p₃ hp₃ hp12 hp13 hp23
    (p₁.1 + x i₁ * p₁.2) (p₁.1 + x i₃ * p₁.2) (p₂.1 + x i₂ * p₂.2)
    hne12_13 hne12_23 hne13_23
    ⟨i₁, i₁, rfl, hv12.symm⟩
    ⟨i₃, i₃, rfl, hv13.symm⟩
    ⟨i₂, i₂, rfl, hv23.symm⟩

/-- Theorem 5(3) (Tagged 3-partite converse): Pulling back any 2D corner-free set `A ⊆ F × F`
via `phiTildeInv` and discarding the `≤ |F|` points with `W = 0` yields a family `ℱ` of size
`≥ |A| - |F|` whose tagged 3-partite 3-uniform hypergraph has no 2-cycles and no Berge 3-cycles. -/
theorem cornerFree_tagged_converse {x₁ x₂ x₃ : F}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (A : Finset (F × F)) (hcf : IsCornerFree A) :
    let ℱ := (A.image (phiTildeInv x₁ x₂ x₃)).filter (fun p => p.2 ≠ 0)
    A.card - Fintype.card F ≤ ℱ.card ∧
    -- No 2-cycles: matching at 2 distinct parts determines `(P, W)` uniquely
    (∀ p₁ ∈ ℱ, ∀ p₂ ∈ ℱ,
      ((p₁.1 + x₁ * p₁.2 = p₂.1 + x₁ * p₂.2 ∧ p₁.1 + x₂ * p₁.2 = p₂.1 + x₂ * p₂.2) ∨
       (p₁.1 + x₁ * p₁.2 = p₂.1 + x₁ * p₂.2 ∧ p₁.1 + x₃ * p₁.2 = p₂.1 + x₃ * p₂.2) ∨
       (p₁.1 + x₂ * p₁.2 = p₂.1 + x₂ * p₂.2 ∧ p₁.1 + x₃ * p₁.2 = p₂.1 + x₃ * p₂.2)) →
      p₁ = p₂) ∧
    -- No tagged Berge 3-cycles (meeting at part 1 between e₁,e₂; part 3 between e₁,e₃; part 2 between e₂,e₃)
    (∀ p₁ ∈ ℱ, ∀ p₂ ∈ ℱ, ∀ p₃ ∈ ℱ,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      p₁.1 + x₁ * p₁.2 = p₂.1 + x₁ * p₂.2 →
      p₁.1 + x₃ * p₁.2 = p₃.1 + x₃ * p₃.2 →
      p₂.1 + x₂ * p₂.2 = p₃.1 + x₂ * p₃.2 → False) := by
  classical
  intro ℱ
  have hbij := phiTilde_bijective_and_sum h12 h13 h23
  have hinv_inj : Function.Injective (phiTildeInv x₁ x₂ x₃) := hbij.2.1.injective
  refine ⟨?_, ?_, ?_⟩
  · have himg_card : (A.image (phiTildeInv x₁ x₂ x₃)).card = A.card :=
      Finset.card_image_of_injective A hinv_inj
    have hbad_le : ((A.image (phiTildeInv x₁ x₂ x₃)).filter (fun p => p.2 = 0)).card ≤ Fintype.card F := by
      have hsub : (A.image (phiTildeInv x₁ x₂ x₃)).filter (fun p => p.2 = 0) ⊆
          Finset.univ.image (fun P : F => (P, (0 : F))) := by
        intro ⟨P, W⟩ h
        rcases Finset.mem_filter.mp h with ⟨_, hW0⟩
        exact Finset.mem_image.mpr ⟨P, Finset.mem_univ P, Prod.ext rfl hW0.symm⟩
      calc ((A.image (phiTildeInv x₁ x₂ x₃)).filter (fun p => p.2 = 0)).card
          ≤ (Finset.univ.image (fun P : F => (P, (0 : F)))).card := Finset.card_le_card hsub
        _ ≤ Fintype.card F := (Finset.card_image_le).trans (by simp)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := A.image (phiTildeInv x₁ x₂ x₃)) (p := fun p : F × F => p.2 = 0)
    rw [himg_card] at hsum
    have hfilt_eq : (A.image (phiTildeInv x₁ x₂ x₃)).filter (fun p => ¬ p.2 = 0) = ℱ := rfl
    rw [hfilt_eq] at hsum
    omega
  · intro p₁ _ p₂ _ h
    have solve2 : ∀ a b : F, a ≠ b →
        p₁.1 + a * p₁.2 = p₂.1 + a * p₂.2 →
        p₁.1 + b * p₁.2 = p₂.1 + b * p₂.2 → p₁ = p₂ := by
      intro a b hab h1 h2
      have hW : (a - b) * (p₁.2 - p₂.2) = 0 := by linear_combination h1 - h2
      have hW_eq : p₁.2 = p₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hW).resolve_left (sub_ne_zero.mpr hab))
      have hP_eq : p₁.1 = p₂.1 := by rw [hW_eq] at h1; linear_combination h1
      exact Prod.ext hP_eq hW_eq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact solve2 x₁ x₂ h12 h1 h2
    · exact solve2 x₁ x₃ h13 h1 h3
    · exact solve2 x₂ x₃ h23 h2 h3
  · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ hp12 hp13 hp23 hv12 hv13 hv23
    have hm1 : phiTilde x₁ x₂ x₃ p₁ ∈ A := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1 with ⟨q, hq, rfl⟩
      rwa [hbij.2.1 q]
    have hm2 : phiTilde x₁ x₂ x₃ p₂ ∈ A := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1 with ⟨q, hq, rfl⟩
      rwa [hbij.2.1 q]
    have hm3 : phiTilde x₁ x₂ x₃ p₃ ∈ A := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₃).1 with ⟨q, hq, rfl⟩
      rwa [hbij.2.1 q]
    set q₁ := phiTilde x₁ x₂ x₃ p₁
    set q₂ := phiTilde x₁ x₂ x₃ p₂
    set q₃ := phiTilde x₁ x₂ x₃ p₃
    have hX12 : q₂.1 = q₁.1 := by simp only [q₁, q₂, phiTilde, hv12]
    have hY13 : q₃.2 = q₁.2 := by simp only [q₁, q₃, phiTilde, hv13]
    have hsum23 : q₂.1 + q₂.2 = q₃.1 + q₃.2 := by
      simp only [q₂, q₃, hbij.2.2, hv23]
    set Δ := q₂.2 - q₁.2
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      have hq_eq : q₂ = q₁ := Prod.ext hX12 (sub_eq_zero.mp h0)
      exact hp12 (hbij.1.injective hq_eq.symm)
    have hq2_eq : q₂ = (q₁.1, q₁.2 + Δ) := Prod.ext hX12 (by simp [Δ])
    have hq3_eq : q₃ = (q₁.1 + Δ, q₁.2) :=
      Prod.ext (by dsimp only [Δ]; linear_combination -hsum23 + hX12 - hY13) hY13
    rw [hq2_eq] at hm2
    rw [hq3_eq] at hm3
    exact hcf q₁.1 q₁.2 Δ hΔ_ne hm1 hm2 hm3

/-- Theorem 5(3) (Random 3-coloring `1/27` untagged `b = 3` extremal converse):
For any family `ℱ ⊆ F × F^*` of size `M`, there exists a 3-coloring `χ : F → Fin 3`
such that at least `M / 27` (i.e. `27 * |ℱ_good| ≥ M`) elements `(P, W) ∈ ℱ` satisfy
`χ(P + x₁ W) = 0`, `χ(P + x₂ W) = 1`, `χ(P + x₃ W) = 2`. -/
theorem random_3coloring_untagged_b3 {x₁ x₂ x₃ : F}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ℱ : Finset (F × F)) (hW_ne : ∀ p ∈ ℱ, p.2 ≠ 0) :
    ∃ χ : F → Fin 3,
      ℱ.card ≤ 27 * (ℱ.filter (fun p =>
        χ (p.1 + x₁ * p.2) = 0 ∧ χ (p.1 + x₂ * p.2) = 1 ∧ χ (p.1 + x₃ * p.2) = 2)).card := by
  classical
  -- Double counting over all `3^|F|` colorings `χ : F → Fin 3`
  let good : (F → Fin 3) → Finset (F × F) := fun χ =>
    ℱ.filter (fun p => χ (p.1 + x₁ * p.2) = 0 ∧ χ (p.1 + x₂ * p.2) = 1 ∧ χ (p.1 + x₃ * p.2) = 2)
  have hcount_p : ∀ p ∈ ℱ,
      27 * (Finset.univ.filter (fun χ : F → Fin 3 =>
        χ (p.1 + x₁ * p.2) = 0 ∧ χ (p.1 + x₂ * p.2) = 1 ∧ χ (p.1 + x₃ * p.2) = 2)).card =
      Fintype.card (F → Fin 3) := by
    intro p hp
    set v₁ := p.1 + x₁ * p.2
    set v₂ := p.1 + x₂ * p.2
    set v₃ := p.1 + x₃ * p.2
    have hv12 : v₁ ≠ v₂ := fun h => h12 (mul_right_cancel₀ (hW_ne p hp) (by linear_combination h))
    have hv13 : v₁ ≠ v₃ := fun h => h13 (mul_right_cancel₀ (hW_ne p hp) (by linear_combination h))
    have hv23 : v₂ ≠ v₃ := fun h => h23 (mul_right_cancel₀ (hW_ne p hp) (by linear_combination h))
    -- Biject `F → Fin 3` with `(Fin 3 × Fin 3 × Fin 3) × ({u : F // u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃} → Fin 3)`
    let rest := {u : F // u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃}
    let e : (F → Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3) × (rest → Fin 3) :=
      { toFun := fun χ => ((χ v₁, χ v₂, χ v₃), fun u => χ u.1)
        invFun := fun ⟨⟨c₁, c₂, c₃⟩, g⟩ u =>
          if h1 : u = v₁ then c₁
          else if h2 : u = v₂ then c₂
          else if h3 : u = v₃ then c₃
          else g ⟨u, h1, h2, h3⟩
        left_inv := fun χ => by
          funext u
          dsimp only
          by_cases h1 : u = v₁
          · rw [dif_pos h1, h1]
          · rw [dif_neg h1]
            by_cases h2 : u = v₂
            · rw [dif_pos h2, h2]
            · rw [dif_neg h2]
              by_cases h3 : u = v₃
              · rw [dif_pos h3, h3]
              · rw [dif_neg h3]
        right_inv := fun ⟨⟨c₁, c₂, c₃⟩, g⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · simp
            · apply Prod.ext
              · simp [hv12.symm]
              · simp [hv13.symm, hv23.symm]
          · funext ⟨u, h1, h2, h3⟩; simp [h1, h2, h3] }
    have hfilt_card : (Finset.univ.filter (fun χ : F → Fin 3 =>
        χ v₁ = 0 ∧ χ v₂ = 1 ∧ χ v₃ = 2)).card = Fintype.card (rest → Fin 3) := by
      let f : (rest → Fin 3) → (F → Fin 3) := fun g => e.symm ((0, 1, 2), g)
      have hf_inj : Function.Injective f := fun g₁ g₂ h => by
        have := e.symm.injective h; exact (Prod.mk.inj this).2
      have himg : Finset.univ.image f = Finset.univ.filter (fun χ : F → Fin 3 =>
          χ v₁ = 0 ∧ χ v₂ = 1 ∧ χ v₃ = 2) := by
        ext χ
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨g, rfl⟩
          have h := e.apply_symm_apply ((0, 1, 2), g)
          have h1 := congr_arg (fun t => t.1.1) h
          have h2 := congr_arg (fun t => t.1.2.1) h
          have h3 := congr_arg (fun t => t.1.2.2) h
          exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun u => χ u.1, ?_⟩
          apply e.injective
          rw [e.apply_symm_apply]
          simp [e, h1, h2, h3]
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    rw [hfilt_card, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin]
  have hdouble : 27 * ∑ χ : F → Fin 3, (good χ).card = Fintype.card (F → Fin 3) * ℱ.card := by
    have hswap : ∑ χ : F → Fin 3, (good χ).card =
        ∑ p ∈ ℱ, (Finset.univ.filter (fun χ : F → Fin 3 =>
          χ (p.1 + x₁ * p.2) = 0 ∧ χ (p.1 + x₂ * p.2) = 1 ∧ χ (p.1 + x₃ * p.2) = 2)).card := by
      simp only [good, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ p ∈ ℱ, 27 * (Finset.univ.filter (fun χ : F → Fin 3 =>
            χ (p.1 + x₁ * p.2) = 0 ∧ χ (p.1 + x₂ * p.2) = 1 ∧ χ (p.1 + x₃ * p.2) = 2)).card
        = ∑ _p ∈ ℱ, Fintype.card (F → Fin 3) := Finset.sum_congr rfl hcount_p
      _ = ℱ.card * Fintype.card (F → Fin 3) := by simp
      _ = Fintype.card (F → Fin 3) * ℱ.card := mul_comm _ _
  have hne : (Finset.univ : Finset (F → Fin 3)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ, _, hχ_max⟩ := Finset.exists_max_image Finset.univ (fun χ => (good χ).card) hne
  refine ⟨χ, ?_⟩
  have hsum_le : ∑ χ' : F → Fin 3, (good χ').card ≤ Fintype.card (F → Fin 3) * (good χ).card := by
    calc ∑ χ' : F → Fin 3, (good χ').card
        ≤ ∑ _χ' : F → Fin 3, (good χ).card := Finset.sum_le_sum (fun χ' _ => hχ_max χ' (Finset.mem_univ _))
      _ = Fintype.card (F → Fin 3) * (good χ).card := by simp
  have hpos : 0 < Fintype.card (F → Fin 3) := Fintype.card_pos
  have hmul : Fintype.card (F → Fin 3) * ℱ.card ≤ Fintype.card (F → Fin 3) * (27 * (good χ).card) := by
    calc Fintype.card (F → Fin 3) * ℱ.card
        = 27 * ∑ χ' : F → Fin 3, (good χ').card := hdouble.symm
      _ ≤ 27 * (Fintype.card (F → Fin 3) * (good χ).card) := Nat.mul_le_mul_left 27 hsum_le
      _ = Fintype.card (F → Fin 3) * (27 * (good χ).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

end CornerReduction

/-! ### Appendix B: Boundary-Locality Exact-Distance Witnesses (`(8, 7)` and `(7, 6)`) -/

section BoundaryWitnesses

/-- Appendix B.1 (Moore girth-5 bound): If a `b`-uniform hypergraph `ℋ` on `N` vertices
has at most one 2-path `(v, e₁, e₂)` joining any unordered pair `{u₁, u₂}` of distinct vertices
(which holds whenever `ℋ` is linear with girth `≥ 5`), then
`∑_v deg(v) * (deg(v) - 1) * (b - 1)^2 ≤ N * (N - 1)`,
and by Cauchy–Schwarz `b * M * (b * M - N) * (b - 1)^2 ≤ N^2 * (N - 1)`. -/
theorem moore_girth5_bound {V : Type*} [Fintype V] [DecidableEq V]
    {b : ℕ} (hb : 2 ≤ b) (ℋ : Finset (Finset V))
    (hunif : ∀ e ∈ ℋ, e.card = b)
    (h2path : ∑ v : V,
        ((ℋ.filter (fun e => v ∈ e)).card * ((ℋ.filter (fun e => v ∈ e)).card - 1)) * (b - 1) ^ 2 ≤
      Fintype.card V * (Fintype.card V - 1)) :
    b * ℋ.card * (b * ℋ.card - Fintype.card V) * (b - 1) ^ 2 ≤
      (Fintype.card V) ^ 2 * (Fintype.card V - 1) := by
  classical
  set N := Fintype.card V
  set M := ℋ.card
  let deg : V → ℕ := fun v => (ℋ.filter (fun e => v ∈ e)).card
  have hsum_deg : ∑ v : V, deg v = b * M := by
    have h1 : ∑ v : V, deg v = ∑ e ∈ ℋ, e.card := by
      simp only [deg, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      simp
    rw [h1, Finset.sum_congr rfl (fun e he => hunif e he), Finset.sum_const, smul_eq_mul, mul_comm]
  -- Cauchy-Schwarz in `ℕ`: `(∑ deg v)^2 ≤ N * ∑ (deg v)^2`
  have hcs : (∑ v : V, deg v) ^ 2 ≤ N * ∑ v : V, (deg v) ^ 2 := by
    have hcs_z : ((∑ v : V, (deg v : ℤ))) ^ 2 ≤ (N : ℤ) * ∑ v : V, (deg v : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2 :=
        Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
      have hexp : ∑ u : V, ∑ v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2 =
          2 * ((N : ℤ) * ∑ u : V, (deg u : ℤ) ^ 2 - (∑ u : V, (deg u : ℤ)) ^ 2) := by
        have h1 : ∀ u v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2 =
            (deg u : ℤ) ^ 2 + (deg v : ℤ) ^ 2 - 2 * ((deg u : ℤ) * (deg v : ℤ)) := fun u v => by ring
        have hsum1 : ∑ u : V, ∑ _v : V, (deg u : ℤ) ^ 2 = (N : ℤ) * ∑ u : V, (deg u : ℤ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, N, mul_comm, Finset.mul_sum]
        have hsum2 : ∑ _u : V, ∑ v : V, (deg v : ℤ) ^ 2 = (N : ℤ) * ∑ u : V, (deg u : ℤ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, N]
        have hsum3 : ∑ u : V, ∑ v : V, (deg u : ℤ) * (deg v : ℤ) = (∑ u : V, (deg u : ℤ)) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
        calc ∑ u : V, ∑ v : V, ((deg u : ℤ) - (deg v : ℤ)) ^ 2
            = (∑ u : V, ∑ _v : V, (deg u : ℤ) ^ 2) + (∑ _u : V, ∑ v : V, (deg v : ℤ) ^ 2) -
              2 * (∑ u : V, ∑ v : V, (deg u : ℤ) * (deg v : ℤ)) := by
              simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 2 * ((N : ℤ) * ∑ u : V, (deg u : ℤ) ^ 2 - (∑ u : V, (deg u : ℤ)) ^ 2) := by
              rw [hsum1, hsum2, hsum3]; ring
      linarith
    exact_mod_cast hcs_z
  have hsq_split : ∑ v : V, (deg v) ^ 2 = ∑ v : V, deg v * (deg v - 1) + ∑ v : V, deg v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    cases h : deg v with
    | zero => simp
    | succ d => simp [sq]; ring
  rw [hsum_deg, hsq_split, hsum_deg] at hcs
  have h2path' : (∑ v : V, deg v * (deg v - 1)) * (b - 1) ^ 2 ≤ N * (N - 1) := by
    rw [Finset.sum_mul]; exact h2path
  have hmul : b * M * (b * M - N) ≤ N * ∑ v : V, deg v * (deg v - 1) := by
    by_cases hle : b * M ≤ N
    · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; exact Nat.zero_le _
    · have hlt : N < b * M := Nat.lt_of_not_ge hle
      have h1 : b * M * (b * M - N) + b * M * N = (b * M) ^ 2 := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hlt), sq]
      have h2 : N * (∑ v : V, deg v * (deg v - 1) + b * M) =
          N * (∑ v : V, deg v * (deg v - 1)) + b * M * N := by ring
      omega
  calc b * M * (b * M - N) * (b - 1) ^ 2
      ≤ (N * ∑ v : V, deg v * (deg v - 1)) * (b - 1) ^ 2 := Nat.mul_le_mul_right _ hmul
    _ = N * ((∑ v : V, deg v * (deg v - 1)) * (b - 1) ^ 2) := by ring
    _ ≤ N * (N * (N - 1)) := Nat.mul_le_mul_left N h2path'
    _ = N ^ 2 * (N - 1) := by ring

/-- Appendix B.2 (Pythagorean `(3, 4)`-pair algebraic identity):
Over any field `F` of characteristic `≠ 2`, if `α, β₁, β₂ ∈ F^*` satisfy `α^2 = β₁^2 + β₂^2`
(with `α^2 ≠ β₁^2`, `α^2 ≠ β₂^2`), then the Lagrange weights
`y₀ = -(α^2 β₁^2 β₂^2)⁻¹` and `y_α = (2 α^2 (α^2 - β₁^2)(α^2 - β₂^2))⁻¹`
satisfy `y₀ + 2 * y_α = 0`, producing an exact weight-7 codeword with weights 3 on `S₁` and 4 on `S₂`. -/
theorem pythagorean_34_pair_identity {F : Type*} [Field F]
    (hchar2 : (2 : F) ≠ 0) {α β₁ β₂ : F}
    (hα : α ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hpyth : α ^ 2 = β₁ ^ 2 + β₂ ^ 2) :
    -(α ^ 2 * β₁ ^ 2 * β₂ ^ 2)⁻¹ +
      2 * (2 * α ^ 2 * (α ^ 2 - β₁ ^ 2) * (α ^ 2 - β₂ ^ 2))⁻¹ = 0 := by
  have hd1 : α ^ 2 - β₁ ^ 2 = β₂ ^ 2 := by linear_combination hpyth
  have hd2 : α ^ 2 - β₂ ^ 2 = β₁ ^ 2 := by linear_combination hpyth
  rw [hd1, hd2]
  have h1 : α ^ 2 * β₁ ^ 2 * β₂ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ₁)) (pow_ne_zero 2 hβ₂)
  have h2 : 2 * α ^ 2 * β₂ ^ 2 * β₁ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hchar2 (pow_ne_zero 2 hα)) (pow_ne_zero 2 hβ₂)) (pow_ne_zero 2 hβ₁)
  field_simp [h1, h2]
  ring

/-- Appendix B.2 (Pythagorean `(3, 4)`-pair disjointness for `p > 160`):
For any prime `p > 160`, `a ∈ {-2, ..., 4}`, and odd `c ∈ {-7, -5, -3, -1, 1, 3, 5}`,
`10 * a^2 ≢ c^2 (mod p)` (regardless of the quadratic character of `10 mod p`). -/
theorem pythagorean_34_disjoint_mod_p {p : ℕ} (hp : 160 < p)
    {a c : ℤ} (ha_lo : -2 ≤ a) (ha_hi : a ≤ 4)
    (hc_lo : -7 ≤ c) (hc_hi : c ≤ 5) (hc_odd : c % 2 ≠ 0) :
    ¬ ((p : ℤ) ∣ 10 * a ^ 2 - c ^ 2) := by
  intro hdvd
  have hc_ne0 : c ≠ 0 := by intro h0; subst h0; simp at hc_odd
  have hc_sq : 1 ≤ c ^ 2 := by
    have hcases : 1 ≤ c ∨ c ≤ -1 := by omega
    rcases hcases with h | h <;> nlinarith
  have hbd_lo : -(160 : ℤ) < 10 * a ^ 2 - c ^ 2 := by nlinarith
  have hbd_hi : 10 * a ^ 2 - c ^ 2 < 160 := by nlinarith
  have hzero : 10 * a ^ 2 - c ^ 2 = 0 := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; exact hk
  -- `c^2 = 10 * a^2` is impossible because `c` is odd while `10 * a^2` is even!
  have heven : (2 : ℤ) ∣ c ^ 2 := ⟨5 * a ^ 2, by linarith⟩
  have h1 : (c * c) % 2 = 0 := by rw [← sq]; exact Int.emod_eq_zero_of_dvd heven
  rw [Int.mul_emod] at h1
  have hmod_cases : c % 2 = 1 := by omega
  rw [hmod_cases] at h1
  norm_num at h1

/-- Theorem 5(1b) dependency-freeness: Any linear `b`-uniform hypergraph `ℋ` (pairwise
intersection `≤ 1`, e.g., disjoint `b`-subsets packed on affine `𝔽_q`-lines via
`affine_lines_inter_le_one`) is `(D, 2)`-dependency-free for every `D ≤ 5` (covering `d ∈ {5, 6}`). -/
theorem pair_inter_le_one_isDepFree {V : Type*} [DecidableEq V] {D : ℕ} (hD : D ≤ 5)
    (ℋ : Finset (Finset V))
    (hinter : ∀ e₁ ∈ ℋ, ∀ e₂ ∈ ℋ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    IsDepFree D 2 ℋ := by
  rintro ⟨u, hu2, S, U, hS_inj, hS_mem, hU_sub, hU_ge, hsum_le, hcov2⟩
  have hu_eq : u = 2 := by
    have h1 : 2 * u ≤ ∑ a : Fin u, (U a).card := by
      calc 2 * u = ∑ _a : Fin u, 2 := by simp [mul_comm]
        _ ≤ ∑ a : Fin u, (U a).card := Finset.sum_le_sum (fun a _ => hU_ge a)
    omega
  subst hu_eq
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
  have hle1 := hinter (S 0) (hS_mem 0) (S 1) (hS_mem 1) hne
  have hge2 : 2 ≤ (S 0 ∩ S 1).card := (hU_ge 0).trans (Finset.card_le_card hsub)
  omega

/-- Theorem 5(1b) Turán `K_b`-packing block count: Packing `q / b` disjoint `b`-subsets on
each of the `q^2 * (q + 1)` affine `𝔽_q`-lines in `𝔽_{q^2}` produces
`q^2 * (q + 1) * (q / b) ≥ q^4 / (2 * b)` blocks for `q ≥ 2 * b`. -/
theorem affine_turan_packing_count {q b : ℕ} (hb : 1 ≤ b) (hq : 2 * b ≤ q) :
    q ^ 4 ≤ 2 * b * (q ^ 2 * (q + 1) * (q / b)) := by
  have hdiv : q ≤ 2 * b * (q / b) := by
    have h1 := Nat.div_add_mod q b
    have h2 : q % b < b := Nat.mod_lt q (by omega)
    have h3 : 1 ≤ q / b := Nat.div_pos (by omega) (by omega)
    nlinarith
  have hq3 : q ^ 3 ≤ q ^ 2 * (q + 1) := by nlinarith
  calc q ^ 4 = q ^ 3 * q := by ring
    _ ≤ (q ^ 2 * (q + 1)) * (2 * b * (q / b)) := Nat.mul_le_mul hq3 hdiv
    _ = 2 * b * (q ^ 2 * (q + 1) * (q / b)) := by ring

/-- Theorem 5(1c) strip-disjoint Behrend no-triangle lemma (girth `≥ 4`):
If 3 directions `u₁, u₂, u₃ ∈ {0, ..., B - 1}^k` lie on a Behrend sphere `∑ (u_i)^2 = R`
and satisfy a weighted 3-AP `c₁ * u₁ + c₂ * u₂ = (c₁ + c₂) * u₃` with `1 ≤ c₁, c₂`
(arising from a Berge 3-cycle of affine lines after zero-carry/zero-wraparound lifting),
then `u₁ = u₂ = u₃`, ruling out all triangles. -/
theorem affine_behrend_no_triangle {k R c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    {u₁ u₂ u₃ : Fin k → ℕ}
    (hR1 : ∑ i : Fin k, (u₁ i) ^ 2 = R)
    (hR2 : ∑ i : Fin k, (u₂ i) ^ 2 = R)
    (hR3 : ∑ i : Fin k, (u₃ i) ^ 2 = R)
    (hap : ∀ i : Fin k, c₁ * u₁ i + c₂ * u₂ i = (c₁ + c₂) * u₃ i) :
    u₁ = u₂ ∧ u₂ = u₃ := by
  exact behrend_sphere_convexity hc₁ hc₂ hR1 hR2 hR3 hap

/-- Theorem 5(2) universal cap-set constant strict inequality (`c_p < p` for every prime `p ≥ 2`):
For every `p ≥ 2`, there exists `x ∈ (0, 1)` such that
`(∑ j ∈ Finset.range p, x^j) / x^((p - 1) / 3) < p`.
Proof: `f(x) = (∑_{j < p} x^j) - p * x^((p-1)/3)` satisfies `f(1) = 0` and
`f'(1) = p(p-1)/2 - p(p-1)/3 = p(p-1)/6 > 0`, so `f(x) < 0` for `x < 1` sufficiently close to `1`. -/
theorem slice_rank_cp_lt_p {p : ℕ} (hp : 2 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      (∑ j ∈ Finset.range p, x ^ j) / x ^ (((p - 1 : ℕ) : ℝ) / 3) < (p : ℝ) := by
  let α : ℝ := ((p - 1 : ℕ) : ℝ) / 3
  let f : ℝ → ℝ := fun x => (∑ j ∈ Finset.range p, x ^ j) - (p : ℝ) * x ^ α
  have hf1 : f 1 = 0 := by
    simp [f, Real.one_rpow]
  -- Derivative of `∑_{j < p} x^j` at `1` is `∑_{j < p} j = p * (p - 1) / 2`
  have hderiv_sum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range p, x ^ j)
      (∑ j ∈ Finset.range p, ((j : ℝ) * (1 : ℝ) ^ (j - 1))) 1 := by
    exact HasDerivAt.fun_sum (fun j _ => by simpa using hasDerivAt_pow j (1 : ℝ))
  have hsum_val : (∑ j ∈ Finset.range p, ((j : ℝ) * (1 : ℝ) ^ (j - 1))) =
      (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * ∑ j ∈ Finset.range p, j = p * (p - 1) := by
      have := Finset.sum_range_id_mul_two p
      linarith
    have hcast : (2 : ℝ) * (∑ j ∈ Finset.range p, (j : ℝ)) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul, hnat]
    have h1 : ∑ j ∈ Finset.range p, ((j : ℝ) * (1 : ℝ) ^ (j - 1)) = ∑ j ∈ Finset.range p, (j : ℝ) := by
      apply Finset.sum_congr rfl; intro j _; simp
    rw [h1]; linarith
  rw [hsum_val] at hderiv_sum
  have hderiv_rpow : HasDerivAt (fun x : ℝ => (p : ℝ) * x ^ α) ((p : ℝ) * (α * (1 : ℝ) ^ (α - 1))) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).const_mul (p : ℝ)
  have hderiv_f : HasDerivAt f ((p : ℝ) * ((p - 1 : ℕ) : ℝ) / 6) 1 := by
    have hsub := hderiv_sum.sub hderiv_rpow
    convert hsub using 1
    simp only [Real.one_rpow, mul_one, α]
    ring
  have hpos_deriv : 0 < (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 6 := by
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp1_r : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
    positivity
  -- From `HasDerivAt f d 1` with `d > 0`, `slope f 1 x → d > 0` as `x → 1`, so for some `x ∈ (0, 1)`,
  -- `(f x - f 1) / (x - 1) > 0`, hence `f x < 0`!
  rw [hasDerivAt_iff_tendsto_slope] at hderiv_f
  have hev := (tendsto_order.mp hderiv_f).1 0 hpos_deriv
  rw [Filter.eventually_iff_exists_mem] at hev
  rcases hev with ⟨U, hU_mem, hU_pos⟩
  rw [Metric.mem_nhdsWithin_iff] at hU_mem
  rcases hU_mem with ⟨ε, hε_pos, hball⟩
  let δ₀ : ℝ := min (1 / 2) (ε / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hδ₀_lt_1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ₀_lt_ε : δ₀ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let x : ℝ := 1 - δ₀
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hx_mem : x ∈ U := by
    apply hball
    refine ⟨?_, Set.mem_compl_singleton_iff.mpr (ne_of_lt hx1)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : x - 1 = -δ₀ := by dsimp [x]; ring
    rw [this, abs_neg, abs_of_pos hδ₀_pos]
    exact hδ₀_lt_ε
  have hslope_pos : 0 < slope f 1 x := hU_pos x hx_mem
  rw [slope_def_field, hf1, sub_zero] at hslope_pos
  have hx_sub_neg : x - 1 < 0 := by linarith
  have hfx_neg : f x < 0 := by
    have hmul := mul_neg_of_pos_of_neg hslope_pos hx_sub_neg
    have hcancel : f x / (x - 1) * (x - 1) = f x := div_mul_cancel₀ _ (ne_of_lt hx_sub_neg)
    linarith
  refine ⟨x, hx0, hx1, ?_⟩
  have hrpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  rw [div_lt_iff₀ hrpow_pos]
  dsimp [f, α] at hfx_neg
  linarith

end BoundaryWitnesses

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
