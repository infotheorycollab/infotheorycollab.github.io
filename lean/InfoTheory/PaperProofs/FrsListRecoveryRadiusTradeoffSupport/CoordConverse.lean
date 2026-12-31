import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Wronskian
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lemma 3 (`lem:coord-converse`): Coordinate-Axis FRS Converse and Reusable Converse Primitives

Provides:
1. `exists_vanishing_indep_polys`: greedy selection of `D` linearly independent polynomials in
   `F[X]_{<k}` vanishing on prescribed block subsets (evaluation-point-independent).
2. `exists_lagrange_bridge_poly`: Lagrange-interpolated polynomial outside a low-dimensional
   subspace (used in Theorem 6).
3. `round_robin_fill`: round-robin list slot assignment on remaining disjoint blocks (used in
   Lemma 3, Chen–Zhang converse, Theorem 4, Theorem 6, Theorem 7).
4. **Lemma 3 (`lem:coord-converse`)**: unconditional positivity of denominators in `R₀`, finite-`n`
   evaluation-point-independent converse, and asymptotic bound `ρ*(R, ℓ, a) ≤ 1 - (ℓ + G * R) / M`.
5. `rhoStar_le_Phi`: self-contained proof of the Chen–Zhang upper bound `ρ*(R, ℓ, a) ≤ Φ_{ℓ,a}(R)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module Polynomial

/-! ### 1. Reusable Converse Primitives -/

/-- Dimension of `Polynomial.degreeLT F k` is `k`. -/
lemma finrank_degreeLT (F : Type*) [Field F] (k : ℕ) :
    finrank F (Polynomial.degreeLT F k) = k := by
  let φ : Polynomial.degreeLT F k ≃ₗ[F] (Fin k → F) :=
    { toFun := fun f i => f.val.coeff i.val
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp
      invFun := fun c => ⟨∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ i.val, by
        rw [Polynomial.mem_degreeLT]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        have hbot : (⊥ : WithBot ℕ) < (k : WithBot ℕ) := WithBot.bot_lt_coe k
        refine (Finset.sup_lt_iff hbot).mpr fun i _ => ?_
        calc
          (Polynomial.C (c i) * Polynomial.X ^ i.val).degree
              ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (i.val : WithBot ℕ) := by
                have h1 : (Polynomial.C (c i)).degree ≤ 0 := Polynomial.degree_C_le
                have h2 : (Polynomial.X ^ i.val : Polynomial F).degree ≤ (i.val : WithBot ℕ) := by
                  rw [Polynomial.degree_X_pow]
                exact add_le_add h1 h2
          _ < (k : WithBot ℕ) := by
                rw [zero_add]
                exact_mod_cast i.isLt⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext m
        have hsum : (∑ i : Fin k, Polynomial.C (f.val.coeff i.val) * Polynomial.X ^ i.val).coeff m =
            ∑ i : Fin k, (Polynomial.C (f.val.coeff i.val) * Polynomial.X ^ i.val).coeff m :=
          map_sum (Polynomial.lcoeff F m) _ _
        change (∑ i : Fin k, Polynomial.C (f.val.coeff i.val) * Polynomial.X ^ i.val).coeff m = f.val.coeff m
        rw [hsum]
        by_cases hm : m < k
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp [Polynomial.coeff_C_mul_X_pow]
          · intro i _ hne
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · symm
            exact Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.property) (by exact_mod_cast le_of_not_gt hm))
          · intro i _
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      right_inv := fun c => by
        ext i
        have hsum : (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val).coeff i.val =
            ∑ j : Fin k, (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff i.val :=
          map_sum (Polynomial.lcoeff F i.val) _ _
        change (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val).coeff i.val = c i
        rw [hsum]
        rw [Finset.sum_eq_single i]
        · simp [Polynomial.coeff_C_mul_X_pow]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h }
  rw [LinearEquiv.finrank_eq φ, Module.finrank_pi, Fintype.card_fin]

/-- Subspace of `F[X]_{<k}` vanishing on all `s` fold coordinates of every block in `B`. -/
def vanishingSubmodule {F : Type} [Field F] {s n k : ℕ} (γ : F) (α : Fin n → F)
    (B : Finset (Fin n)) : Submodule F (Polynomial.degreeLT F k) where
  carrier := {f | ∀ i ∈ B, ∀ t : Fin s, f.val.eval (γ ^ t.val * α i) = 0}
  add_mem' := fun ha hb i hi t => by simp [ha i hi t, hb i hi t]
  zero_mem' := fun _ _ _ => by simp
  smul_mem' := fun c x ha i hi t => by
    change (c • x.val).eval (γ ^ t.val * α i) = 0
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ha i hi t, mul_zero]

/-- Dimension lower bound for the subspace of `F[X]_{<k}` vanishing on a block subset `B`. -/
lemma finrank_vanishing_ge {F : Type} [Field F] {s n k : ℕ} (γ : F) (α : Fin n → F)
    (B : Finset (Fin n)) :
    k - s * B.card ≤ finrank F (vanishingSubmodule (s := s) (k := k) γ α B) := by
  have : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  let ev : Polynomial.degreeLT F k →ₗ[F] ((B × Fin s) → F) :=
    { toFun := fun f p => f.val.eval (γ ^ p.2.val * α p.1.val)
      map_add' := fun x y => by ext p; simp
      map_smul' := fun c x => by
        ext p
        change (c • x.val).eval _ = c * x.val.eval _
        rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C] }
  have hker : LinearMap.ker ev = vanishingSubmodule (s := s) (k := k) γ α B := by
    ext f
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Prod.forall, Subtype.forall,
      vanishingSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, ev, LinearMap.coe_mk, AddHom.coe_mk]
  have hrn := ev.finrank_range_add_finrank_ker
  rw [hker, finrank_degreeLT] at hrn
  have hrange : finrank F (LinearMap.range ev) ≤ s * B.card := by
    have h1 := Submodule.finrank_le (LinearMap.range ev)
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] at h1
    exact h1
  omega

/-- Greedy selection of `D` linearly independent polynomials `f_0, ..., f_{D-1} ∈ F[X]_{<k}`
with each `f_j` vanishing on all `s` fold coordinates of every block in `B j`, whenever
`s * (B j).card + D ≤ k`. Independent of the evaluation points `α`. -/
theorem exists_vanishing_indep_polys {F : Type} [Field F] {s n k : ℕ}
    (γ : F) (α : Fin n → F) (D : ℕ) (B : Fin D → Finset (Fin n))
    (hB : ∀ j : Fin D, s * (B j).card + D ≤ k) :
    ∃ f : Fin D → Polynomial F,
      (∀ j, f j ∈ Polynomial.degreeLT F k) ∧
      (∀ j, ∀ i ∈ B j, ∀ t : Fin s, (f j).eval (γ ^ t.val * α i) = 0) ∧
      LinearIndependent F f := by
  classical
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  -- Induct on m ≤ D to build f : Fin m → Polynomial.degreeLT F k
  suffices h : ∀ m : ℕ, (hm : m ≤ D) →
      ∃ f : Fin m → Polynomial.degreeLT F k,
        (∀ j : Fin m, ∀ i ∈ B ⟨j.val, lt_of_lt_of_le j.isLt hm⟩, ∀ t : Fin s,
          (f j).val.eval (γ ^ t.val * α i) = 0) ∧
        LinearIndependent F f by
    obtain ⟨f, hvan, hli⟩ := h D le_rfl
    refine ⟨fun j => (f j).val, fun j => (f j).property, hvan, ?_⟩
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    apply Subtype.ext
    simpa using hc
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨f, hvan, hli⟩ := ih (Nat.le_of_succ_le hm)
    let j₀ : Fin D := ⟨m, hm⟩
    let W := vanishingSubmodule (s := s) (k := k) γ α (B j₀)
    have hW_dim : D ≤ finrank F W := by
      have h1 := finrank_vanishing_ge (F := F) (s := s) (k := k) γ α (B j₀)
      have h2 := hB j₀
      change D ≤ finrank F (vanishingSubmodule (s := s) (k := k) γ α (B j₀))
      omega
    let S_span : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (Set.range f)
    have hS_dim : finrank F S_span ≤ m := by
      have h1 : finrank F S_span ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
      have h2 : (Set.range f).toFinset = Finset.univ.image f := by
        ext x; simp
      rw [h2] at h1
      exact le_trans h1 (le_trans Finset.card_image_le (by simp))
    have hnot_le : ¬ (W ≤ S_span) := by
      intro hle
      have := Submodule.finrank_mono hle
      omega
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    rcases hnot_le with ⟨w, hwW, hwS⟩
    let f' : Fin (m + 1) → Polynomial.degreeLT F k := fun j =>
      if h : j.val < m then f ⟨j.val, h⟩ else w
    refine ⟨f', ?_, ?_⟩
    · intro j i hi t
      by_cases hjm : j.val < m
      · have hval : f' j = f ⟨j.val, hjm⟩ := dif_pos hjm
        rw [hval]
        exact hvan ⟨j.val, hjm⟩ i hi t
      · have hval : f' j = w := dif_neg hjm
        rw [hval]
        have hjeq : j.val = m := by have := j.isLt; omega
        have hi' : i ∈ B j₀ := by
          convert hi using 2
          exact Fin.ext hjeq.symm
        exact hwW i hi' t
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      have hcast : ∀ j : Fin m, f' j.castSucc = f j := fun j => dif_pos j.isLt
      have hlast_f : f' (Fin.last m) = w := dif_neg (by simp [Fin.last])
      simp_rw [hcast, hlast_f] at hc
      have hlast : c (Fin.last m) = 0 := by
        by_contra hne
        have hw_mem : w ∈ S_span := by
          have h1 : c (Fin.last m) • w = -∑ j : Fin m, c j.castSucc • f j :=
            eq_neg_of_add_eq_zero_right hc
          have heq : w = (c (Fin.last m))⁻¹ • (-∑ j : Fin m, c j.castSucc • f j) := by
            rw [← h1, inv_smul_smul₀ hne w]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_))
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        exact hwS hw_mem
      intro j
      by_cases hjm : j.val < m
      · rw [hlast, zero_smul, add_zero] at hc
        exact Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc ⟨j.val, hjm⟩
      · have hjeq : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
        rw [hjeq]; exact hlast

/-- Lagrange-interpolated bridge polynomial outside a subspace `U` of dimension `< D`
when `s * C.card + D ≤ k` and the `s * C.card` evaluation points on `C` are pairwise distinct. -/
theorem exists_lagrange_bridge_poly {F : Type} [Field F] [Fintype F]
    {s n k : ℕ} {γ : F} {α : Fin n → F} (hV : ValidFRS F s n k γ α)
    (C : Finset (Fin n)) (target : Fin n → Fin s → F)
    (U : Submodule F (Polynomial.degreeLT F k)) (D : ℕ)
    (hU_dim : finrank F U < D) (hC_bud : s * C.card + D ≤ k) :
    ∃ f : Polynomial.degreeLT F k,
      f ∉ U ∧ ∀ i ∈ C, ∀ t : Fin s, f.val.eval (γ ^ t.val * α i) = target i t := by
  classical
  haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
  let pts : Finset (Fin n × Fin s) := C ×ˢ (Finset.univ : Finset (Fin s))
  let v : Fin n × Fin s → F := fun p => γ ^ p.2.val * α p.1
  have hv_inj : Function.Injective v := hV.hdistinct
  let lagBasis : Fin n × Fin s → Polynomial F := fun x =>
    ∏ y ∈ pts.erase x, Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))
  have hlag_deg : ∀ x ∈ pts, (lagBasis x).degree < (pts.card : WithBot ℕ) := by
    intro x hx
    have h1 : (lagBasis x).degree ≤ ∑ y ∈ pts.erase x,
        (Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))).degree :=
      Polynomial.degree_prod_le _ _
    have h2 : ∀ y ∈ pts.erase x,
        (Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))).degree ≤ 1 := by
      intro y _
      calc
        (Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))).degree
            ≤ (Polynomial.C ((v x - v y)⁻¹)).degree + (Polynomial.X - Polynomial.C (v y)).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C])
        _ = 1 := zero_add 1
    have h3 : ∑ y ∈ pts.erase x,
        (Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))).degree ≤
        ((pts.erase x).card : WithBot ℕ) := by
      calc
        ∑ y ∈ pts.erase x, _ ≤ ∑ _y ∈ pts.erase x, (1 : WithBot ℕ) := Finset.sum_le_sum h2
        _ = ((pts.erase x).card : WithBot ℕ) := by simp
    have h4 : (pts.erase x).card < pts.card := Finset.card_erase_lt_of_mem hx
    exact lt_of_le_of_lt (le_trans h1 h3) (by exact_mod_cast h4)
  have hlag_self : ∀ x ∈ pts, (lagBasis x).eval (v x) = 1 := by
    intro x _
    change (Polynomial.evalRingHom (v x)) (lagBasis x) = 1
    dsimp only [lagBasis]
    rw [map_prod]
    apply Finset.prod_eq_one
    intro y hy
    have hne : v x - v y ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hy).1 (hv_inj h).symm
    change (Polynomial.C ((v x - v y)⁻¹) * (Polynomial.X - Polynomial.C (v y))).eval (v x) = 1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, inv_mul_cancel₀ hne]
  have hlag_other : ∀ x ∈ pts, ∀ z ∈ pts, z ≠ x → (lagBasis x).eval (v z) = 0 := by
    intro x _ z hz hzx
    change (Polynomial.evalRingHom (v z)) (lagBasis x) = 0
    dsimp only [lagBasis]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzx, hz⟩) ?_
    change (Polynomial.C ((v x - v z)⁻¹) * (Polynomial.X - Polynomial.C (v z))).eval (v z) = 0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, mul_zero]
  let p₀_poly : Polynomial F := ∑ x ∈ pts, Polynomial.C (target x.1 x.2) * lagBasis x
  have hp₀_deg : p₀_poly ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT]
    have hcard : pts.card = s * C.card := by simp [pts, Finset.card_product, Nat.mul_comm]
    have hle : (pts.card : WithBot ℕ) ≤ (k : WithBot ℕ) := by
      rw [hcard]; exact_mod_cast (by omega : s * C.card ≤ k)
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    have hbot : (⊥ : WithBot ℕ) < (k : WithBot ℕ) := WithBot.bot_lt_coe k
    refine (Finset.sup_lt_iff hbot).mpr fun x hx => ?_
    have hCmul : (Polynomial.C (target x.1 x.2) * lagBasis x).degree ≤ (lagBasis x).degree := by
      calc
        (Polynomial.C (target x.1 x.2) * lagBasis x).degree
            ≤ (Polynomial.C (target x.1 x.2)).degree + (lagBasis x).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (lagBasis x).degree := add_le_add Polynomial.degree_C_le le_rfl
        _ = (lagBasis x).degree := zero_add _
    exact lt_of_le_of_lt hCmul (lt_of_lt_of_le (hlag_deg x hx) hle)
  have hp₀_eval : ∀ i ∈ C, ∀ t : Fin s, p₀_poly.eval (γ ^ t.val * α i) = target i t := by
    intro i hi t
    have hmem : (i, t) ∈ pts := Finset.mem_product.mpr ⟨hi, Finset.mem_univ t⟩
    change (Polynomial.evalRingHom (v (i, t))) p₀_poly = target i t
    dsimp only [p₀_poly]
    rw [map_sum]
    rw [Finset.sum_eq_single (i, t)]
    · change (Polynomial.C (target i t) * lagBasis (i, t)).eval (v (i, t)) = target i t
      rw [Polynomial.eval_mul, Polynomial.eval_C, hlag_self (i, t) hmem, mul_one]
    · intro x hx hne
      change (Polynomial.C (target x.1 x.2) * lagBasis x).eval (v (i, t)) = 0
      rw [Polynomial.eval_mul, hlag_other x hx (i, t) hmem hne.symm, mul_zero]
    · intro h; exact absurd hmem h
  let p₀ : Polynomial.degreeLT F k := ⟨p₀_poly, hp₀_deg⟩
  let W := vanishingSubmodule (s := s) (k := k) γ α C
  have hW_dim : D ≤ finrank F W := by
    have h1 := finrank_vanishing_ge (F := F) (s := s) (k := k) γ α C
    change D ≤ finrank F (vanishingSubmodule (s := s) (k := k) γ α C)
    omega
  have hnot_le : ¬ (W ≤ U) := fun hle => by have := Submodule.finrank_mono hle; omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  rcases hnot_le with ⟨w, hwW, hwU⟩
  by_cases hp₀U : p₀ ∈ U
  · refine ⟨p₀ + w, fun hmem => hwU ?_, fun i hi t => ?_⟩
    · have : w = (p₀ + w) - p₀ := by abel
      rw [this]; exact U.sub_mem hmem hp₀U
    · change (p₀.val + w.val).eval _ = target i t
      rw [Polynomial.eval_add, hp₀_eval i hi t, hwW i hi t, add_zero]
  · exact ⟨p₀, hp₀U, hp₀_eval⟩

/-- Round-robin list-slot assignment on a subset of remaining blocks `R_blocks ⊆ Fin n`:
given messages `msg : Fin M → Polynomial F` and deficit requirements `d : Fin M → ℕ` with
`∀ m, d m ≤ R_blocks.card` and `∑ m, d m ≤ ℓ * R_blocks.card`, there exist input lists
`S_rem : Fin n → Finset (Fin s → F)` with `∀ i ∈ R_blocks, (S_rem i).card ≤ ℓ` such that
each message `msg m` hits `S_rem` on at least `d m` blocks in `R_blocks`. -/
theorem round_robin_fill {F : Type} [Field F] [DecidableEq F] {s n M : ℕ}
    (γ : F) (α : Fin n → F) (ℓ : ℕ)
    (R_blocks : Finset (Fin n)) (msg : Fin M → Polynomial F) (d : Fin M → ℕ)
    (hd_le : ∀ m : Fin M, d m ≤ R_blocks.card)
    (hd_sum : ∑ m : Fin M, d m ≤ ℓ * R_blocks.card) :
    ∃ S_rem : Fin n → Finset (Fin s → F),
      (∀ i ∈ R_blocks, (S_rem i).card ≤ ℓ) ∧
      (∀ m : Fin M, d m ≤ (R_blocks.filter fun i => frsCodeword (s := s) γ α (msg m) i ∈ S_rem i).card) := by
  classical
  let n' := R_blocks.card
  by_cases hn' : n' = 0
  · refine ⟨fun _ => ∅, fun _ _ => by simp, fun m => ?_⟩
    have hm0 : d m = 0 := by have := hd_le m; omega
    simp [hm0]
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero hn'
  -- Enumerate R_blocks via Fin n' ≃ R_blocks
  let eB : Fin n' ≃ R_blocks := (Fintype.equivFinOfCardEq (Fintype.card_coe R_blocks)).symm
  let b : Fin n' → Fin n := fun r => (eB r).val
  have hb_mem : ∀ r : Fin n', b r ∈ R_blocks := fun r => (eB r).property
  have hb_inj : Function.Injective b := fun r₁ r₂ h => eB.injective (Subtype.ext h)
  -- Prefix sums pref m = ∑_{j < m} d j
  let pref : Fin M → ℕ := fun m => ∑ j : Fin M with j.val < m.val, d j
  have hpref_step : ∀ m : Fin M, pref m + d m ≤ ∑ j : Fin M, d j := by
    intro m
    have hsub : (Finset.univ.filter fun j : Fin M => j.val ≤ m.val) =
        insert m (Finset.univ.filter fun j : Fin M => j.val < m.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases hEq : j = m
        · exact Or.inl hEq
        · exact Or.inr (lt_of_le_of_ne h (fun hv => hEq (Fin.ext hv)))
      · rintro (rfl | hlt); exact le_refl _; exact le_of_lt hlt
    have hnot : m ∉ Finset.univ.filter (fun j : Fin M => j.val < m.val) := by simp
    have h1 : pref m + d m = ∑ j : Fin M with j.val ≤ m.val, d j := by
      rw [hsub, Finset.sum_insert hnot, add_comm]
    rw [h1]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- Intervals [pref m, pref m + d m) are pairwise disjoint!
  have hdisj : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ t : ℕ,
      ¬ ((pref m₁ ≤ t ∧ t < pref m₁ + d m₁) ∧ (pref m₂ ≤ t ∧ t < pref m₂ + d m₂)) := by
    intro m₁ m₂ hne t ⟨h1, h2⟩
    have hmono : ∀ a b : Fin M, a.val < b.val → pref a + d a ≤ pref b := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter fun j : Fin M => j.val < a.val) ⊆
          (Finset.univ.filter fun j : Fin M => j.val < b.val) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hlt
        · exact hab
        · exact lt_trans hlt hab
      have hnot : a ∉ Finset.univ.filter (fun j : Fin M => j.val < a.val) := by simp
      calc
        pref a + d a = ∑ j ∈ insert a (Finset.univ.filter fun j : Fin M => j.val < a.val), d j := by
          rw [Finset.sum_insert hnot, add_comm]
        _ ≤ pref b := Finset.sum_le_sum_of_subset hsub
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · have := hmono m₁ m₂ hlt; omega
    · have := hmono m₂ m₁ hgt; omega
  -- For each slot t < ℓ * n', assign at most one message m with pref m ≤ t < pref m + d m
  -- Build S_rem i as the image of assigned messages at block i
  let assigned (r : Fin n') : Finset (Fin M) :=
    Finset.univ.filter fun m => ∃ q : Fin ℓ, pref m ≤ q.val * n' + r.val ∧ q.val * n' + r.val < pref m + d m
  have hassigned_card : ∀ r : Fin n', (assigned r).card ≤ ℓ := by
    intro r
    -- Each m ∈ assigned r picks a witness q : Fin ℓ, and the map m ↦ q is injective by hdisj!
    have hex : ∀ m ∈ assigned r, ∃ q : Fin ℓ, pref m ≤ q.val * n' + r.val ∧ q.val * n' + r.val < pref m + d m :=
      fun m hm => (Finset.mem_filter.mp hm).2
    let pick : assigned r → Fin ℓ := fun m => Classical.choose (hex m.val m.property)
    have hpick_inj : Function.Injective pick := by
      intro m₁ m₂ heq
      by_contra hne
      have h1 := Classical.choose_spec (hex m₁.val m₁.property)
      have h2 := Classical.choose_spec (hex m₂.val m₂.property)
      have h2' : pref m₂.val ≤ (pick m₁).val * n' + r.val ∧ (pick m₁).val * n' + r.val < pref m₂.val + d m₂.val := by
        rw [heq]; exact h2
      exact hdisj m₁.val m₂.val (fun h => hne (Subtype.ext h)) ((pick m₁).val * n' + r.val) ⟨h1, h2'⟩
    have hle := Fintype.card_le_of_injective pick hpick_inj
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  let S_rem : Fin n → Finset (Fin s → F) := fun i =>
    if hi : i ∈ R_blocks then
      (assigned (eB.symm ⟨i, hi⟩)).image fun m => frsCodeword (s := s) γ α (msg m) i
    else ∅
  refine ⟨S_rem, ?_, ?_⟩
  · intro i hi
    simp only [S_rem, dif_pos hi]
    exact le_trans Finset.card_image_le (hassigned_card _)
  · intro m
    -- Map k : Fin (d m) to block b ⟨(pref m + k.val) % n', _⟩ ∈ R_blocks
    let blk : Fin (d m) → Fin n := fun k => b ⟨(pref m + k.val) % n', Nat.mod_lt _ hn'_pos⟩
    have hblk_inj : Function.Injective blk := by
      intro k₁ k₂ h
      have hmod := Fin.mk.inj (hb_inj h)
      have h1 : k₁.val < n' := lt_of_lt_of_le k₁.isLt (hd_le m)
      have h2 : k₂.val < n' := lt_of_lt_of_le k₂.isLt (hd_le m)
      -- Two numbers in [pref m, pref m + n') with equal mod n' must be equal
      have hsub : (pref m + k₁.val) % n' = (pref m + k₂.val) % n' := hmod
      have hdiv : ∀ a b : ℕ, a < n' → b < n' → (pref m + a) % n' = (pref m + b) % n' → a = b := by
        intro a b ha hb hm
        have hq1 := Nat.div_add_mod (pref m + a) n'
        have hq2 := Nat.div_add_mod (pref m + b) n'
        have hd : (pref m + a) / n' = (pref m + b) / n' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hge : (pref m + a) / n' + 1 ≤ (pref m + b) / n' := hlt
            have hmul : n' * ((pref m + a) / n' + 1) ≤ n' * ((pref m + b) / n') :=
              Nat.mul_le_mul_left n' hge
            rw [Nat.mul_add_one] at hmul
            omega
          · have hge : (pref m + b) / n' + 1 ≤ (pref m + a) / n' := hgt
            have hmul : n' * ((pref m + b) / n' + 1) ≤ n' * ((pref m + a) / n') :=
              Nat.mul_le_mul_left n' hge
            rw [Nat.mul_add_one] at hmul
            omega
        rw [hd, hm] at hq1
        omega
      exact Fin.ext (hdiv k₁.val k₂.val h1 h2 hsub)
    have hblk_mem : ∀ k : Fin (d m), blk k ∈ R_blocks.filter fun i =>
        frsCodeword (s := s) γ α (msg m) i ∈ S_rem i := by
      intro k
      let r : Fin n' := ⟨(pref m + k.val) % n', Nat.mod_lt _ hn'_pos⟩
      have hmemR : b r ∈ R_blocks := hb_mem r
      refine Finset.mem_filter.mpr ⟨hmemR, ?_⟩
      change frsCodeword (s := s) γ α (msg m) (b r) ∈ S_rem (b r)
      simp only [S_rem, dif_pos hmemR]
      apply Finset.mem_image_of_mem
      have hsymm : eB.symm ⟨b r, hmemR⟩ = r := eB.symm_apply_apply r
      rw [hsymm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
      let q_val := (pref m + k.val) / n'
      have hlt_tot : pref m + k.val < ℓ * n' := by
        have h1 := hpref_step m
        have h2 := k.isLt
        change pref m + k.val < ℓ * R_blocks.card
        omega
      have hq_lt : q_val < ℓ := by
        rw [Nat.div_lt_iff_lt_mul hn'_pos]
        simpa [Nat.mul_comm] using hlt_tot
      refine ⟨⟨q_val, hq_lt⟩, ?_, ?_⟩
      · have hdm : q_val * n' + r.val = pref m + k.val := by
          dsimp only [q_val, r]
          rw [Nat.mul_comm, Nat.div_add_mod]
        change pref m ≤ q_val * n' + r.val
        omega
      · have hdm : q_val * n' + r.val = pref m + k.val := by
          dsimp only [q_val, r]
          rw [Nat.mul_comm, Nat.div_add_mod]
        change q_val * n' + r.val < pref m + d m
        have := k.isLt; omega
    have hcard_img : (Finset.univ.image blk).card = d m := by
      rw [Finset.card_image_of_injective _ hblk_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_img]
    exact Finset.card_le_card fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      exact hblk_mem k

/-! ### 2. Lemma 3 (`lem:coord-converse`): Coordinate-Axis FRS Converse -/

/-- Combinatorial data of an `M`-point configuration `P ⊆ F^D` for Lemma 3:
for each coordinate axis `j : Fin D`, a choice `F_j` of at most `ℓ` vectors in `Fin D → F`
(representing the `≤ ℓ` chosen fibers along axis `j`, where two vectors in `P` share an axis-`j`
fiber iff they agree on all coordinates `≠ j`). -/
structure CoordConfig (F : Type) [Field F] [DecidableEq F] (D ℓ M : ℕ) where
  P : Finset (Fin D → F)
  hP_card : P.card = M
  /-- Chosen fibers on each axis `j`, represented by at most `ℓ` values of the projection
  dropping coordinate `j` (setting coordinate `j` to `0`). -/
  chosen : Fin D → Finset (Fin D → F)
  hchosen_card : ∀ j, (chosen j).card ≤ ℓ

/-- Projection dropping coordinate `j` (setting coordinate `j` to `0`). -/
def dropCoord {F : Type} [Field F] {D : ℕ} (j : Fin D) (p : Fin D → F) : Fin D → F :=
  Function.update p j 0

/-- Number of axes `j` on which `p ∈ P` falls into a chosen fiber. -/
def CoordConfig.hitAxes {F : Type} [Field F] [DecidableEq F] {D ℓ M : ℕ}
    (cfg : CoordConfig F D ℓ M) (p : Fin D → F) : ℕ :=
  (Finset.univ.filter fun j : Fin D => dropCoord j p ∈ cfg.chosen j).card

/-- Total excess `G = ∑_{j} (|covered on axis j| - ℓ)` as a real/integer (in applications `G ≥ 0`
and `∑_{p ∈ P} hitAxes p = D * ℓ + G`). -/
def CoordConfig.totalCovered {F : Type} [Field F] [DecidableEq F] {D ℓ M : ℕ}
    (cfg : CoordConfig F D ℓ M) : ℕ :=
  ∑ p ∈ cfg.P, cfg.hitAxes p

/-- **Lemma 3 (`lem:coord-converse`), Part 1 (Unconditional Positivity of Denominators)**:
Whenever `D ≥ 1`, `ℓ < M`, `∑_{p ∈ P} c(p) = D * ℓ + G`, and `c_min ≤ c(p) ≤ c_max` for all `p ∈ P`:
`0 < M * c_max - G` and `0 < M * D + G - M * c_min`. -/
theorem lemma_coord_converse_denominators_pos {D ℓ M G c_max c_min : ℕ}
    (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ) (hℓM : ℓ < M)
    (hmax : D * ℓ + G ≤ M * c_max) (hmin : M * c_min ≤ D * ℓ + G) :
    (0 : ℝ) < (M : ℝ) * (c_max : ℝ) - (G : ℝ) ∧
    (0 : ℝ) < (M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ) := by
  have h1 : 0 < D * ℓ := Nat.mul_pos hD hℓ
  have h2 : 0 < D * (M - ℓ) := Nat.mul_pos hD (Nat.sub_pos_of_lt hℓM)
  have hcast1 : (D * ℓ : ℝ) ≤ (M : ℝ) * (c_max : ℝ) - (G : ℝ) := by
    have : ((D * ℓ + G : ℕ) : ℝ) ≤ ((M * c_max : ℕ) : ℝ) := Nat.cast_le.mpr hmax
    push_cast at this; linarith
  have hcast2 : (D * (M - ℓ) : ℝ) ≤ (M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ) := by
    have hnat : D * (M - ℓ) + M * c_min ≤ M * D + G := by
      have : D * (M - ℓ) + D * ℓ = M * D := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hℓM), Nat.mul_comm]
      omega
    have hreal : ((D * (M - ℓ) + M * c_min : ℕ) : ℝ) ≤ ((M * D + G : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    have hsub : ((M - ℓ : ℕ) : ℝ) = (M : ℝ) - (ℓ : ℝ) := Nat.cast_sub (le_of_lt hℓM)
    rw [hsub] at hreal; linarith
  have h1r : (0 : ℝ) < (D * ℓ : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) < (D * (M - ℓ) : ℝ) := by
    have : (0 : ℝ) < ((D * (M - ℓ) : ℕ) : ℝ) := Nat.cast_pos.mpr h2
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hℓM)] at this
    exact this
  exact ⟨lt_of_lt_of_le h1r hcast1, lt_of_lt_of_le h2r hcast2⟩

private lemma coord_converse_miss_arith
    (n H ℓ M G z : ℕ) (R : ℝ) (hn_pos : (0 : ℝ) < n) (hM_pos : (0 : ℝ) < M)
    (hz_gt_Rn : R * (n : ℝ) - 3 < (z : ℝ))
    (hH_gt : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) - 1 < (H : ℝ)) :
    (n : ℝ) - (H : ℝ) ≤
      (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) + (1 + 3 * (G : ℝ) / (M : ℝ)) / (n : ℝ)) * (n : ℝ) := by
  have h1 : (G : ℝ) * (R * (n : ℝ) - 3) ≤ (G : ℝ) * (z : ℝ) :=
    mul_le_mul_of_nonneg_left (le_of_lt hz_gt_Rn) (Nat.cast_nonneg G)
  have h2 : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ) - 3)) / (M : ℝ) ≤
      ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
  have h3 : ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) - 3 * (G : ℝ) / (M : ℝ) =
      ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ) - 3)) / (M : ℝ) := by ring
  have hdiv_n : (1 + 3 * (G : ℝ) / (M : ℝ)) / (n : ℝ) * (n : ℝ) = 1 + 3 * (G : ℝ) / (M : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hn_pos)
  have hsimp : (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) + (1 + 3 * (G : ℝ) / (M : ℝ)) / (n : ℝ)) * (n : ℝ) =
      (n : ℝ) - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) + (1 + 3 * (G : ℝ) / (M : ℝ)) := by
    rw [add_mul, sub_mul, one_mul, hdiv_n]
  linarith [hH_gt, h2, h3, hsimp]

/-- **Lemma 3 (`lem:coord-converse`), Part 2 (Finite-`n` Evaluation-Point-Independent Converse)**:
For any `0 < R < R₀` and `s ≥ D`, there exist `n₀` and `C = 1 + 3 * G / M` such that for every
`n ≥ n₀`, every finite field `F` with `ValidFRS F s n ⌊R*s*n⌋₊ γ α`, and every `CoordConfig`
with parameters `(D, G, c_max, c_min)`, the FRS code fails to be
`(1 - (ℓ + G * R) / M + C / n, ℓ, M - 1)`-list-recoverable. -/
theorem lemma_coord_converse_finite
    (D ℓ M G c_max c_min : ℕ) (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ) (hℓM : ℓ < M)
    (hmax : D * ℓ + G ≤ M * c_max) (hmin : M * c_min ≤ D * ℓ + G)
    (R : ℝ) (hR0 : 0 < R)
    (hR_lt1 : R < (ℓ : ℝ) / ((M : ℝ) * (c_max : ℝ) - (G : ℝ)))
    (hR_lt2 : R < ((M - ℓ : ℕ) : ℝ) / ((M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ)))
    (s : ℕ) (hs : D ≤ s) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
        ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α →
        ∀ cfg : CoordConfig F D ℓ M,
          cfg.totalCovered = D * ℓ + G →
          (∀ p ∈ cfg.P, c_min ≤ cfg.hitAxes p ∧ cfg.hitAxes p ≤ c_max) →
          ¬ IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α
              (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) + (1 + 3 * (G : ℝ) / (M : ℝ)) / (n : ℝ))
              ℓ (M - 1) := by
  classical
  obtain ⟨hden1, hden2⟩ := lemma_coord_converse_denominators_pos hD hℓ hℓM hmax hmin
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_le_of_lt (Nat.zero_le ℓ) hℓM
    exact_mod_cast this
  let gap1 : ℝ := ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) - (c_max : ℝ) * R
  let gap2 : ℝ := (1 - (D : ℝ) * R) - (((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) - (c_min : ℝ) * R)
  have hgap1 : 0 < gap1 := by
    dsimp only [gap1]
    rw [lt_div_iff₀ hden1] at hR_lt1
    have hmul : (c_max : ℝ) * R * (M : ℝ) < (ℓ : ℝ) + (G : ℝ) * R := by linarith
    rw [sub_pos, lt_div_iff₀ hM_pos]; linarith
  have hgap2 : 0 < gap2 := by
    dsimp only [gap2]
    rw [lt_div_iff₀ hden2] at hR_lt2
    have hsub : ((M - ℓ : ℕ) : ℝ) = (M : ℝ) - (ℓ : ℝ) := Nat.cast_sub (le_of_lt hℓM)
    rw [hsub] at hR_lt2
    have hmul : ((ℓ : ℝ) + (G : ℝ) * R) - (c_min : ℝ) * R * (M : ℝ) < (M : ℝ) * (1 - (D : ℝ) * R) := by
      linarith
    rw [sub_pos, sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]; linarith
  have hDR_lt1 : (D : ℝ) * R < 1 := by
    have hsub : ((M - ℓ : ℕ) : ℝ) = (M : ℝ) - (ℓ : ℝ) := Nat.cast_sub (le_of_lt hℓM)
    have hle_den : (D : ℝ) * ((M : ℝ) - (ℓ : ℝ)) ≤
        (M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ) := by
      have hcast : ((M * c_min : ℕ) : ℝ) ≤ ((D * ℓ + G : ℕ) : ℝ) := Nat.cast_le.mpr hmin
      push_cast at hcast; linarith
    have hlt_inv : R < 1 / (D : ℝ) := by
      have hMl_pos : (0 : ℝ) < (M : ℝ) - (ℓ : ℝ) := by
        have : (ℓ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hℓM; linarith
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      calc
        R < ((M - ℓ : ℕ) : ℝ) / ((M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ)) := hR_lt2
        _ = ((M : ℝ) - (ℓ : ℝ)) / ((M : ℝ) * (D : ℝ) + (G : ℝ) - (M : ℝ) * (c_min : ℝ)) := by rw [hsub]
        _ ≤ ((M : ℝ) - (ℓ : ℝ)) / ((D : ℝ) * ((M : ℝ) - (ℓ : ℝ))) :=
            div_le_div_of_nonneg_left (le_of_lt hMl_pos) (mul_pos hD_pos hMl_pos) hle_den
        _ = 1 / (D : ℝ) := by field_simp
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    rw [lt_div_iff₀ hD_pos] at hlt_inv; linarith
  -- Choose n₀ large enough that k ≥ s, D * z < n, and deficits satisfy (1) & (2)
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((1 + 3 * (G : ℝ) / (M : ℝ)) / gap1)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((3 * (c_min : ℝ) + 1) / gap2)
  obtain ⟨N3, hN3⟩ := exists_nat_gt ((s : ℝ) / (R * (s : ℝ)) + 2)
  obtain ⟨N4, hN4⟩ := exists_nat_gt (1 / (1 - (D : ℝ) * R) + 1)
  refine ⟨max (max N1 N2) (max N3 N4) + 1, fun n hn F _ _ _ γ α hV cfg hcov haxes => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 1 ≤ s := le_trans hD hs
    exact_mod_cast this
  let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
  have hk_ge_s : s ≤ k := by
    have h1 : (N3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N3 < n)
    have h2 : (s : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := by
      have hRs : 0 < R * (s : ℝ) := mul_pos hR0 hs_pos
      have h3 : (s : ℝ) / (R * (s : ℝ)) + 2 < (n : ℝ) := lt_trans hN3 h1
      have h4 : (s : ℝ) < ((n : ℝ) - 2) * (R * (s : ℝ)) := (div_lt_iff₀ hRs).mp (by linarith)
      nlinarith
    exact Nat.le_floor h2
  let z := k / s - 1
  have hz_le_Rn : (z : ℝ) ≤ R * (n : ℝ) - 1 := by
    have h1 : (k / s : ℕ) * s ≤ k := Nat.div_mul_le_self k s
    have h2 : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
    have h3 : ((k / s : ℕ) : ℝ) * (s : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := by
      exact le_trans (by exact_mod_cast h1) h2
    have h4 : ((k / s : ℕ) : ℝ) ≤ R * (n : ℝ) := by nlinarith
    have hks_pos : 1 ≤ k / s := Nat.div_pos hk_ge_s (by omega)
    have hz_cast : (z : ℝ) = ((k / s : ℕ) : ℝ) - 1 := Nat.cast_sub hks_pos
    linarith
  have hz_gt_Rn : R * (n : ℝ) - 3 < (z : ℝ) := by
    have hk_gt : R * (s : ℝ) * (n : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (R * (s : ℝ) * (n : ℝ)); linarith
    have hdiv : (k : ℝ) < (((k / s : ℕ) + 1 : ℕ) : ℝ) * (s : ℝ) := by
      have : k < (k / s + 1) * s := by
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add (a := k) (b := s) (by omega)
      exact_mod_cast this
    have hks_pos : 1 ≤ k / s := Nat.div_pos hk_ge_s (by omega)
    have hz_cast : (z : ℝ) = ((k / s : ℕ) : ℝ) - 1 := Nat.cast_sub hks_pos
    push_cast at hdiv
    have h5 : R * (s : ℝ) * (n : ℝ) - (s : ℝ) < (((k / s : ℕ) : ℝ) + 1) * (s : ℝ) := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_trans hD hs)
      linarith
    have h6 : R * (n : ℝ) - 1 < ((k / s : ℕ) : ℝ) + 1 := by nlinarith
    linarith
  have hDz_lt_n : D * z < n := by
    have h1 : (D : ℝ) * (z : ℝ) ≤ (D : ℝ) * (R * (n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hz_le_Rn (Nat.cast_nonneg D)
    have h2 : (D : ℝ) * R * (n : ℝ) < (n : ℝ) := by nlinarith
    have : ((D * z : ℕ) : ℝ) < (n : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hsz_add_D : s * z + D ≤ k := by
    have hks_pos : 1 ≤ k / s := Nat.div_pos hk_ge_s (by omega)
    have h1 : s * (k / s) ≤ k := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self k s
    have h2 : s * z + s = s * (k / s) := by
      dsimp only [z]
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hks_pos]
    omega
  -- Partition D * z blocks into D disjoint groups B_j of size z
  let B : Fin D → Finset (Fin n) := fun j =>
    (Finset.univ : Finset (Fin z)).image fun t =>
      ⟨j.val * z + t.val, by
        have hj := j.isLt; have ht := t.isLt
        have : j.val * z + t.val < (j.val + 1) * z := by rw [Nat.add_one_mul]; omega
        have : (j.val + 1) * z ≤ D * z := Nat.mul_le_mul_right z hj
        omega⟩
  have hB_card : ∀ j : Fin D, (B j).card = z := by
    intro j
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => Fin.ext (by
      have := Fin.mk.inj h; omega)), Finset.card_univ, Fintype.card_fin]
  have hB_disj : ∀ j₁ j₂ : Fin D, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨t₂, _, hEq⟩
    have hval := Fin.mk.inj hEq
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · have : (j₁.val + 1) * z ≤ j₂.val * z := Nat.mul_le_mul_right z hlt
      rw [Nat.add_one_mul] at this; omega
    · have : (j₂.val + 1) * z ≤ j₁.val * z := Nat.mul_le_mul_right z hgt
      rw [Nat.add_one_mul] at this; omega
  -- Pick D linearly independent polynomials f_j ∈ degreeLT F k vanishing on B_j
  obtain ⟨f, hf_deg, hf_van, hf_li⟩ :=
    exists_vanishing_indep_polys (s := s) (k := k) γ α D B (fun j => by rw [hB_card j]; exact hsz_add_D)
  -- Associate each p ∈ cfg.P with message msg p = ∑ j, C (p j) * f j
  let msgOf : (Fin D → F) → Polynomial F := fun p => ∑ j : Fin D, Polynomial.C (p j) * f j
  have hmsg_deg : ∀ p, msgOf p ∈ Polynomial.degreeLT F k := fun p =>
    Submodule.sum_mem _ fun j _ => by
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hf_deg j)
  have hmsg_inj : Function.Injective msgOf := by
    intro p₁ p₂ h
    have h0 : ∑ j : Fin D, (p₁ j - p₂ j) • f j = 0 := by
      have hsub : msgOf p₁ - msgOf p₂ = 0 := sub_eq_zero.mpr h
      rw [← hsub]
      simp only [msgOf, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul, map_sub, sub_mul]
    ext j
    have := Fintype.linearIndependent_iff.mp hf_li (fun j => p₁ j - p₂ j) h0 j
    exact sub_eq_zero.mp this
  -- Enumerate cfg.P by Fin M
  let eP : Fin M ≃ cfg.P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cfg.hP_card])).symm
  let H : ℕ := (ℓ * n + G * z) / M
  have hH_le : (H : ℝ) ≤ ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have : H * M ≤ ℓ * n + G * z := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hH_gt : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) - 1 < (H : ℝ) := by
    have : ℓ * n + G * z < (H + 1) * M := by
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add (a := ℓ * n + G * z) (b := M) (by omega)
    have hreal : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) < ((H : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast this
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_pos]; linarith
  -- Remaining blocks R_blocks = univ \ ⋃ j, B j
  let U_blocks : Finset (Fin n) := Finset.univ.biUnion B
  have hU_card : U_blocks.card = D * z := by
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hB_disj j₁ j₂ hne)]
    simp [hB_card]
  let R_blocks : Finset (Fin n) := Finset.univ \ U_blocks
  have hR_card : R_blocks.card = n - D * z := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
  -- Deficits d m = H - cfg.hitAxes (eP m) * z
  have hH_ge_cmax : c_max * z ≤ H := by
    have h1 : (N1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N1 < n)
    have h2 : (1 + 3 * (G : ℝ) / (M : ℝ)) < gap1 * (n : ℝ) := by
      have := (div_lt_iff₀ hgap1).mp (lt_trans hN1 h1); nlinarith
    have h3 : (c_max : ℝ) * (z : ℝ) < (H : ℝ) + 1 := by
      have h4 : (c_max : ℝ) * (z : ℝ) ≤ (c_max : ℝ) * R * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith : (z : ℝ) ≤ R * (n : ℝ)) (Nat.cast_nonneg c_max)
        linarith
      have h5 : ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) - 3 * (G : ℝ) / (M : ℝ) ≤
          ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) := by
        have : (G : ℝ) * (R * (n : ℝ) - 3) ≤ (G : ℝ) * (z : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hz_gt_Rn) (Nat.cast_nonneg G)
        have hle_div : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ) - 3)) / (M : ℝ) ≤
            ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
        linarith [show ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) - 3 * (G : ℝ) / (M : ℝ) =
          ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ) - 3)) / (M : ℝ) by ring]
      dsimp only [gap1] at h2
      linarith
    have : (c_max * z : ℕ) < H + 1 := by exact_mod_cast h3
    omega
  have hd_le_rem : ∀ m : Fin M, H - cfg.hitAxes (eP m).val * z ≤ R_blocks.card := by
    intro m
    have hcmin : c_min ≤ cfg.hitAxes (eP m).val := (haxes (eP m).val (eP m).property).1
    have h1 : (N2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N2 < n)
    have h2 : 3 * (c_min : ℝ) + 1 < gap2 * (n : ℝ) := by
      have := (div_lt_iff₀ hgap2).mp (lt_trans hN2 h1); nlinarith
    have h3 : (H : ℝ) - (c_min : ℝ) * (z : ℝ) ≤ (n : ℝ) - (D : ℝ) * (z : ℝ) := by
      have hGz : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) ≤
          ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) := by
        have : (G : ℝ) * (z : ℝ) ≤ (G : ℝ) * (R * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith : (z : ℝ) ≤ R * (n : ℝ)) (Nat.cast_nonneg G)
        have : ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (z : ℝ)) / (M : ℝ) ≤
            ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ))) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
        linarith [show ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) * (n : ℝ) =
          ((ℓ : ℝ) * (n : ℝ) + (G : ℝ) * (R * (n : ℝ))) / (M : ℝ) by ring]
      have hDz : (D : ℝ) * (z : ℝ) ≤ (D : ℝ) * R * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith : (z : ℝ) ≤ R * (n : ℝ)) (Nat.cast_nonneg D)
        linarith
      have hcmin_z : (c_min : ℝ) * R * (n : ℝ) - 3 * (c_min : ℝ) ≤ (c_min : ℝ) * (z : ℝ) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hz_gt_Rn) (Nat.cast_nonneg c_min)
        linarith
      dsimp only [gap2] at h2
      linarith
    have h4 : H - c_min * z ≤ n - D * z := by
      have hcz : c_min * z ≤ H := le_trans (Nat.mul_le_mul_right z (le_trans hcmin (haxes _ (eP m).property).2)) hH_ge_cmax
      have hnat : ((H - c_min * z : ℕ) : ℝ) ≤ ((n - D * z : ℕ) : ℝ) := by
        rw [Nat.cast_sub hcz, Nat.cast_sub (le_of_lt hDz_lt_n)]
        push_cast; exact h3
      exact_mod_cast hnat
    rw [hR_card]
    have : c_min * z ≤ cfg.hitAxes (eP m).val * z := Nat.mul_le_mul_right z hcmin
    omega
  have hd_sum : ∑ m : Fin M, (H - cfg.hitAxes (eP m).val * z) ≤ ℓ * R_blocks.card := by
    have hle_each : ∀ m : Fin M, cfg.hitAxes (eP m).val * z ≤ H := fun m =>
      le_trans (Nat.mul_le_mul_right z (haxes _ (eP m).property).2) hH_ge_cmax
    have hsum_add : ∑ m : Fin M, (H - cfg.hitAxes (eP m).val * z) +
        ∑ m : Fin M, cfg.hitAxes (eP m).val * z = M * H := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ m : Fin M, (H - cfg.hitAxes (eP m).val * z) + cfg.hitAxes (eP m).val * z = H :=
        fun m => Nat.sub_add_cancel (hle_each m)
      simp [Finset.sum_congr rfl (fun m _ => h1 m)]
    have hsum_axes : ∑ m : Fin M, cfg.hitAxes (eP m).val * z = (D * ℓ + G) * z := by
      rw [← Finset.sum_mul, ← hcov]
      congr 1
      unfold CoordConfig.totalCovered
      rw [← Finset.sum_attach cfg.P]
      exact Fintype.sum_equiv eP (fun m => cfg.hitAxes (eP m).val) (fun x => cfg.hitAxes x.val) (fun _ => rfl)
    have hMH : M * H ≤ ℓ * n + G * z := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    rw [hR_card, Nat.mul_sub]
    have h1 : ℓ * (D * z) = D * ℓ * z := by ring
    have h2 : (D * ℓ + G) * z = D * ℓ * z + G * z := by ring
    omega
  -- Apply round_robin_fill on R_blocks
  obtain ⟨S_rem, hS_rem_card, hS_rem_hits⟩ :=
    round_robin_fill (s := s) γ α ℓ R_blocks (fun m => msgOf (eP m).val)
      (fun m => H - cfg.hitAxes (eP m).val * z) hd_le_rem hd_sum
  -- Combine lists on B_j (j : Fin D) and R_blocks
  let Slist : Fin n → Finset (Fin s → F) := fun i =>
    if hi : ∃ j : Fin D, i ∈ B j then
      let j := Classical.choose hi
      (cfg.chosen j).image fun q => frsCodeword (s := s) γ α (msgOf q) i
    else S_rem i
  have hSlist_card : ∀ i : Fin n, (Slist i).card ≤ ℓ := by
    intro i
    by_cases hi : ∃ j : Fin D, i ∈ B j
    · simp only [Slist, dif_pos hi]
      exact le_trans Finset.card_image_le (cfg.hchosen_card _)
    · simp only [Slist, dif_neg hi]
      have hiR : i ∈ R_blocks := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ i, fun hmem => ?_⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨j, _, h⟩
        exact hi ⟨j, h⟩
      exact hS_rem_card i hiR
  -- Every message msgOf (eP m) gets ≥ H total hits!
  have hhits_ge : ∀ m : Fin M, H ≤ frsHitCount (frsCodeword (s := s) γ α (msgOf (eP m).val)) Slist := by
    intro m
    let p := (eP m).val
    -- Hits on B_j for each j with dropCoord j p ∈ cfg.chosen j
    have hB_hits : ∀ j : Fin D, dropCoord j p ∈ cfg.chosen j →
        ∀ i ∈ B j, frsCodeword (s := s) γ α (msgOf p) i ∈ Slist i := by
      intro j hj i hi
      have hex : ∃ j' : Fin D, i ∈ B j' := ⟨j, hi⟩
      have hjeq : Classical.choose hex = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj _ _ hne) (Classical.choose_spec hex) hi
      simp only [Slist, dif_pos hex, hjeq]
      refine Finset.mem_image.mpr ⟨dropCoord j p, hj, ?_⟩
      -- msgOf (dropCoord j p) and msgOf p agree at all fold coordinates of block i ∈ B j
      funext t
      change (msgOf (dropCoord j p)).eval (γ ^ t.val * α i) = (msgOf p).eval (γ ^ t.val * α i)
      have hsum1 : (msgOf (dropCoord j p)).eval (γ ^ t.val * α i) =
          ∑ j' : Fin D, (Polynomial.C (dropCoord j p j') * f j').eval (γ ^ t.val * α i) :=
        map_sum (Polynomial.evalRingHom (γ ^ t.val * α i)) _ _
      have hsum2 : (msgOf p).eval (γ ^ t.val * α i) =
          ∑ j' : Fin D, (Polynomial.C (p j') * f j').eval (γ ^ t.val * α i) :=
        map_sum (Polynomial.evalRingHom (γ ^ t.val * α i)) _ _
      rw [hsum1, hsum2]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C]
      by_cases hjj : j' = j
      · subst hjj
        rw [hf_van j' i hi t, mul_zero, mul_zero]
      · simp [dropCoord, Function.update_of_ne hjj]
    -- Count hits in (⋃_{j hit} B j) ∪ (R_blocks filtered by S_rem)
    let J_hit : Finset (Fin D) := Finset.univ.filter fun j => dropCoord j p ∈ cfg.chosen j
    let A_set : Finset (Fin n) := J_hit.biUnion B
    let R_set : Finset (Fin n) := R_blocks.filter fun i => frsCodeword (s := s) γ α (msgOf p) i ∈ S_rem i
    have hA_card : A_set.card = cfg.hitAxes p * z := by
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hB_disj j₁ j₂ hne)]
      simp [hB_card, J_hit, CoordConfig.hitAxes]
    have hAR_disj : Disjoint A_set R_set := by
      rw [Finset.disjoint_left]
      intro i hiA hiR
      have hiU : i ∈ U_blocks := by
        rcases Finset.mem_biUnion.mp hiA with ⟨j, _, hj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1).2 hiU
    have hsub_hits : A_set ∪ R_set ⊆ Finset.univ.filter fun i => frsCodeword (s := s) γ α (msgOf p) i ∈ Slist i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases Finset.mem_union.mp hi with hiA | hiR
      · rcases Finset.mem_biUnion.mp hiA with ⟨j, hj, hij⟩
        exact hB_hits j (Finset.mem_filter.mp hj).2 i hij
      · have hnotU : ¬ ∃ j : Fin D, i ∈ B j := by
          rintro ⟨j, hij⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1).2
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hij⟩)
        simp only [Slist, dif_neg hnotU]
        exact (Finset.mem_filter.mp hiR).2
    have htot := Finset.card_le_card hsub_hits
    rw [Finset.card_union_of_disjoint hAR_disj, hA_card] at htot
    have hR_ge := hS_rem_hits m
    have hle_H : cfg.hitAxes p * z ≤ H :=
      le_trans (Nat.mul_le_mul_right z (haxes p (eP m).property).2) hH_ge_cmax
    dsimp only [R_set, p] at htot
    change H ≤ (Finset.univ.filter fun i => frsCodeword (s := s) γ α (msgOf (eP m).val) i ∈ Slist i).card
    omega
  -- Contradict IsFRSListRecoverable using Mset = cfg.P.image msgOf (card = M > M - 1)
  intro hLR
  let Mset : Finset (Polynomial F) := cfg.P.image msgOf
  have hMset_card : Mset.card = M := by
    rw [Finset.card_image_of_injective _ hmsg_inj, cfg.hP_card]
  have hMset_le := hLR Slist hSlist_card Mset
    (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩; exact hmsg_deg p)
    (fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      let m := eP.symm ⟨p, hp⟩
      have hpm : (eP m).val = p := congrArg Subtype.val (eP.apply_symm_apply ⟨p, hp⟩)
      have hhit := hhits_ge m
      rw [hpm] at hhit
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := s) γ α (msgOf p)) Slist
      have hmiss : (frsMissCount (frsCodeword (s := s) γ α (msgOf p)) Slist : ℝ) ≤ (n : ℝ) - (H : ℝ) := by
        have : frsMissCount (frsCodeword (s := s) γ α (msgOf p)) Slist + H ≤ n := by omega
        have hreal : ((frsMissCount (frsCodeword (s := s) γ α (msgOf p)) Slist : ℕ) : ℝ) + (H : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast this
        linarith
      have hbound : (n : ℝ) - (H : ℝ) ≤
          (1 - ((ℓ : ℝ) + (G : ℝ) * R) / (M : ℝ) + (1 + 3 * (G : ℝ) / (M : ℝ)) / (n : ℝ)) * (n : ℝ) :=
        coord_converse_miss_arith n H ℓ M G z R hn_pos hM_pos hz_gt_Rn hH_gt
      exact le_trans hmiss hbound)
  omega

/-- Existence of a valid FRS instantiation over a prime field `ZMod p` for any `s, n ≥ 1` and
`1 ≤ k ≤ s * n` (pick any prime `p > s * n`, a generator `γ` of `(ZMod p)ˣ`, and `α_i = γ^{s*i}`). -/
lemma exists_validFRS_prime (s n k : ℕ) (hs : 1 ≤ s) (hn : 1 ≤ n) (hk_pos : 1 ≤ k) (hk_le : k ≤ s * n) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (γ : ZMod p) (α : Fin n → ZMod p),
      s * n < p ∧ ValidFRS (ZMod p) s n k γ α := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (s * n + 1)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt : s * n < p := by omega
  -- (ZMod p)ˣ is cyclic, pick a generator g
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let γ : ZMod p := g.val
  have hγ_ne : γ ≠ 0 := g.ne_zero
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hord : orderOf γ = p - 1 := by
    have h1 : orderOf g = Fintype.card (ZMod p)ˣ := by
      rw [← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have h2 : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
    have h3 : orderOf (g : ZMod p) = orderOf g :=
      orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective g
    rw [h3, h1, h2]
  let α : Fin n → ZMod p := fun i => γ ^ (s * i.val)
  have hα_ne : ∀ i : Fin n, α i ≠ 0 := fun i => pow_ne_zero _ hγ_ne
  have hdistinct : Function.Injective (fun q : Fin n × Fin s => γ ^ q.2.val * α q.1) := by
    intro q₁ q₂ hq
    simp only [α, ← pow_add] at hq
    have he1 : q₁.2.val + s * q₁.1.val < p - 1 := by
      have h1 := q₁.1.isLt; have h2 := q₁.2.isLt
      have : s * q₁.1.val + s ≤ s * n := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left s h1
      omega
    have he2 : q₂.2.val + s * q₂.1.val < p - 1 := by
      have h1 := q₂.1.isLt; have h2 := q₂.2.isLt
      have : s * q₂.1.val + s ≤ s * n := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left s h1
      omega
    have heq : q₁.2.val + s * q₁.1.val = q₂.2.val + s * q₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : γ ^ ((q₂.2.val + s * q₂.1.val) - (q₁.2.val + s * q₁.1.val)) = 1 := by
          have h1 : γ ^ (q₁.2.val + s * q₁.1.val) *
              γ ^ ((q₂.2.val + s * q₂.1.val) - (q₁.2.val + s * q₁.1.val)) =
              γ ^ (q₂.2.val + s * q₂.1.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) (by rw [h1, hq, mul_one])
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        rw [hord] at hdvd
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        omega
      · have hpow : γ ^ ((q₁.2.val + s * q₁.1.val) - (q₂.2.val + s * q₂.1.val)) = 1 := by
          have h1 : γ ^ (q₂.2.val + s * q₂.1.val) *
              γ ^ ((q₁.2.val + s * q₁.1.val) - (q₂.2.val + s * q₂.1.val)) =
              γ ^ (q₁.2.val + s * q₁.1.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) (by rw [h1, ← hq, mul_one])
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        rw [hord] at hdvd
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
        omega
    have hq1_eq : q₁.1 = q₂.1 := by
      have hdiv1 : (q₁.2.val + s * q₁.1.val) / s = q₁.1.val := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt q₁.2.isLt, zero_add]
      have hdiv2 : (q₂.2.val + s * q₂.1.val) / s = q₂.1.val := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt q₂.2.isLt, zero_add]
      exact Fin.ext (by rw [← hdiv1, ← hdiv2, heq])
    have hq2_eq : q₁.2 = q₂.2 := by
      rw [hq1_eq] at heq
      exact Fin.ext (by omega)
    exact Prod.ext hq1_eq hq2_eq
  exact ⟨p, ⟨hp_prime⟩, γ, α, hp_gt,
    ⟨hs, hn, hk_pos, hk_le, by rw [hcard]; exact hp_gt, hγ_ne, by rw [hcard]; exact hord, hα_ne, hdistinct⟩⟩

/-- **Lemma 3 (`lem:coord-converse`), Part 3 (Asymptotic Upper Bound, eq. (10))**:
Whenever configurations `P ⊆ F^D` with the same combinatorial parameters `(D, G, c_max, c_min)`
exist over all sufficiently large prime fields `ZMod p`, we have
`ρ*(R, ℓ, a) ≤ 1 - (ℓ + G * R) / M` for all `0 < R < R₀`. -/
theorem lemma_coord_converse_asymp
    (D ℓ a G c_max c_min : ℕ) (hD : 1 ≤ D) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a)
    (hmax : D * ℓ + G ≤ ℓ ^ a * c_max) (hmin : ℓ ^ a * c_min ≤ D * ℓ + G)
    (R : ℝ) (hR0 : 0 < R)
    (hR_lt1 : R < (ℓ : ℝ) / (((ℓ ^ a : ℕ) : ℝ) * (c_max : ℝ) - (G : ℝ)))
    (hR_lt2 : R < (((ℓ ^ a - ℓ : ℕ) : ℝ)) /
      (((ℓ ^ a : ℕ) : ℝ) * (D : ℝ) + (G : ℝ) - ((ℓ ^ a : ℕ) : ℝ) * (c_min : ℝ)))
    (hU_nonneg : 0 ≤ 1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ a : ℕ) : ℝ))
    (hcfg : ∃ q₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], q₀ ≤ p →
      ∃ cfg : CoordConfig (ZMod p) D ℓ (ℓ ^ a),
        cfg.totalCovered = D * ℓ + G ∧
        (∀ x ∈ cfg.P, c_min ≤ cfg.hitAxes x ∧ cfg.hitAxes x ≤ c_max)) :
    rhoStar R ℓ a ≤ 1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ a : ℕ) : ℝ) := by
  have hℓM : ℓ < ℓ ^ a := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ < ℓ ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
  apply rhoStar_le_of_not_achievable hU_nonneg
  intro ρ hρ_gt hρ_lt1 hach
  rcases hach.2.2 with ⟨s₀, hs₀⟩
  let s := max s₀ (max D 1)
  have hs_ge : D ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_pos : 1 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases hs₀ s (le_max_left _ _) with ⟨n₀, hn₀⟩
  obtain ⟨n₁, hn₁⟩ := lemma_coord_converse_finite D ℓ (ℓ ^ a) G c_max c_min
    hD (by omega) hℓM hmax hmin R hR0 hR_lt1 hR_lt2 s hs_ge
  rcases hcfg with ⟨q₀, hq₀⟩
  let C : ℝ := 1 + 3 * (G : ℝ) / ((ℓ ^ a : ℕ) : ℝ)
  let diff_val : ℝ := ρ - (1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ a : ℕ) : ℝ))
  have hdiff_pos : 0 < diff_val := by dsimp only [diff_val]; linarith
  obtain ⟨N_C, hN_C⟩ := exists_nat_gt (C / diff_val)
  obtain ⟨N_k, hN_k⟩ := exists_nat_gt (1 / (R * (s : ℝ)) + 1)
  let n := max (max n₀ n₁) (max (max N_C N_k) (q₀ + 1)) + 1
  have hn_ge0 : n₀ ≤ n := by omega
  have hn_ge1 : n₁ ≤ n := by omega
  have hn_pos : 1 ≤ n := by omega
  have hk_pos : 1 ≤ ⌊R * (s : ℝ) * (n : ℝ)⌋₊ := by
    have hRs : 0 < R * (s : ℝ) := mul_pos hR0 (by exact_mod_cast hs_pos)
    have h1 : (N_k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_k < n)
    have h2 : 1 / (R * (s : ℝ)) < (n : ℝ) := by linarith
    have h3 : 1 < R * (s : ℝ) * (n : ℝ) := by
      have := (div_lt_iff₀ hRs).mp h2; linarith
    exact Nat.le_floor (le_of_lt h3)
  have hk_le : ⌊R * (s : ℝ) * (n : ℝ)⌋₊ ≤ s * n := by
    have hR1 : R < 1 := by
      have hsub : ((ℓ ^ a - ℓ : ℕ) : ℝ) = ((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ) := Nat.cast_sub (le_of_lt hℓM)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hMl_pos : (0 : ℝ) < ((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ) := by
        have : (ℓ : ℝ) < ((ℓ ^ a : ℕ) : ℝ) := Nat.cast_lt.mpr hℓM; linarith
      have hle_den : (D : ℝ) * (((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ)) ≤
          ((ℓ ^ a : ℕ) : ℝ) * (D : ℝ) + (G : ℝ) - ((ℓ ^ a : ℕ) : ℝ) * (c_min : ℝ) := by
        have hcast : ((ℓ ^ a * c_min : ℕ) : ℝ) ≤ ((D * ℓ + G : ℕ) : ℝ) := Nat.cast_le.mpr hmin
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at hcast
        linarith
      have hlt_inv : R < 1 / (D : ℝ) := by
        calc R < ((ℓ ^ a - ℓ : ℕ) : ℝ) / _ := hR_lt2
          _ = (((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ)) / _ := by rw [hsub]
          _ ≤ (((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ)) / ((D : ℝ) * (((ℓ ^ a : ℕ) : ℝ) - (ℓ : ℝ))) :=
              div_le_div_of_nonneg_left (le_of_lt hMl_pos) (mul_pos hD_pos hMl_pos) hle_den
          _ = 1 / (D : ℝ) := by field_simp
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have : 1 / (D : ℝ) ≤ 1 := div_le_one_of_le₀ this (le_of_lt hD_pos)
      linarith
    apply Nat.floor_le_of_le
    have hsn_nonneg : (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by positivity
    rw [Nat.cast_mul]
    nlinarith
  obtain ⟨p, hp_fact, γ, α, hp_gt, hV⟩ := exists_validFRS_prime s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ hs_pos hn_pos hk_pos hk_le
  have hp_ge_q₀ : q₀ ≤ p := by
    have : n ≤ s * n := Nat.le_mul_of_pos_left n hs_pos
    omega
  obtain ⟨cfg, hcov, haxes⟩ := hq₀ p hp_ge_q₀
  have hnotLR := hn₁ n hn_ge1 (ZMod p) γ α hV cfg hcov haxes
  have hLR := hn₀ n hn_ge0 (ZMod p) γ α hV
  -- Since (1 - (ℓ + GR)/M + C/n) ≤ ρ, hLR implies the weaker radius too!
  have hrad_le : 1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ a : ℕ) : ℝ) + C / (n : ℝ) ≤ ρ := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h1 : (N_C : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N_C < n)
    have h2 : C / diff_val < (n : ℝ) := lt_trans hN_C h1
    have h3 : C < (n : ℝ) * diff_val := (div_lt_iff₀ hdiff_pos).mp h2
    have h4 : C / (n : ℝ) < diff_val := (div_lt_iff₀ hn_r).mpr (by linarith)
    dsimp only [diff_val] at h4
    linarith
  apply hnotLR
  intro S hS Mset hM hmiss
  refine hLR S hS Mset hM fun f hf => ?_
  exact le_trans (hmiss f hf) (mul_le_mul_of_nonneg_right hrad_le (Nat.cast_nonneg n))

/-! ### 3. Self-Contained Chen–Zhang Upper Bound `ρ*(R, ℓ, a) ≤ Φ_{ℓ,a}(R)` -/

/-- Self-contained proof of the Chen–Zhang universal upper bound (Cor. 3.2 of Chen–Zhang 2025):
for all `ℓ ≥ 2`, `a ≥ 2`, and `0 < R < (a - 1) / a`, `ρ*(R, ℓ, a) ≤ Φ_{ℓ,a}(R)`. -/
theorem rhoStar_le_Phi (ℓ a : ℕ) (hℓ : 2 ≤ ℓ) (ha : 2 ≤ a) (R : ℝ)
    (hR0 : 0 < R) (hR_lt : R < ((a : ℝ) - 1) / (a : ℝ)) :
    rhoStar R ℓ a ≤ Phi ℓ a R := by
  classical
  have hM_pos : 1 ≤ ℓ ^ a := Nat.one_le_pow a ℓ (by omega)
  have hℓM : ℓ < ℓ ^ a := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ < ℓ ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hPhi_nonneg : 0 ≤ Phi ℓ a R := by
    unfold Phi
    apply mul_nonneg
    · have : (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt hℓM)) (by positivity)
      linarith
    · have h1 : (a : ℝ) * R < (a : ℝ) - 1 := by
        have := (lt_div_iff₀ ha_pos).mp hR_lt
        linarith
      have h2 : (a : ℝ) * R / ((a : ℝ) - 1) < 1 := (div_lt_one ha1_pos).mpr h1
      linarith
  apply rhoStar_le_of_not_achievable hPhi_nonneg
  intro ρ hρ_gt hρ_lt1 hach
  rcases hach.2.2 with ⟨s₀, hs₀⟩
  let s := max s₀ a
  have hs_ge : a ≤ s := le_max_right _ _
  have hs_pos : 1 ≤ s := le_trans (by omega) hs_ge
  rcases hs₀ s (le_max_left _ _) with ⟨n₀, hn₀⟩
  let diff_val : ℝ := ρ - Phi ℓ a R
  have hdiff : 0 < diff_val := by dsimp only [diff_val]; linarith
  let gapR : ℝ := 1 - (a : ℝ) * R / ((a : ℝ) - 1)
  have hgapR : 0 < gapR := by
    dsimp only [gapR]
    have h1 : (a : ℝ) * R < (a : ℝ) - 1 := by
      have := (lt_div_iff₀ ha_pos).mp hR_lt; linarith
    have h2 : (a : ℝ) * R / ((a : ℝ) - 1) < 1 := (div_lt_one ha1_pos).mpr h1
    linarith
  let C : ℝ := 1 + 3 * (a : ℝ)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (C / diff_val)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((a : ℝ) / (R * (s : ℝ)) + 2)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (1 / gapR + 2)
  let n := max (max n₀ (max N1 N2)) (max N3 (ℓ + 1)) + 1
  have hn_pos : 1 ≤ n := by omega
  have hRs_pos : 0 < R * (s : ℝ) := mul_pos hR0 (by exact_mod_cast hs_pos)
  let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
  have hk_ge_a : a ≤ k := by
    have h1 : (N2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N2 < n)
    have h2 : (a : ℝ) / (R * (s : ℝ)) < (n : ℝ) := by linarith
    have h3 : (a : ℝ) < R * (s : ℝ) * (n : ℝ) := by
      have := (div_lt_iff₀ hRs_pos).mp h2; linarith
    exact Nat.le_floor (le_of_lt h3)
  have hk_le : k ≤ s * n := by
    have hR1 : R < 1 := lt_trans hR_lt ((div_lt_one ha_pos).mpr (by linarith))
    apply Nat.floor_le_of_le
    have hsn_nonneg : (0 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by positivity
    rw [Nat.cast_mul]
    nlinarith
  obtain ⟨p, hp_fact, γ, α, hp_gt, hV⟩ :=
    exists_validFRS_prime s n k hs_pos hn_pos (le_trans (by omega) hk_ge_a) hk_le
  have hp_ge_ℓ : ℓ ≤ p := by
    have : n ≤ s * n := Nat.le_mul_of_pos_left n hs_pos
    omega
  -- Choose z₁ = (k - a) / ((a - 1) * s)
  let z₁ := (k - a) / ((a - 1) * s)
  have hz1_le : (z₁ : ℝ) ≤ R * (n : ℝ) / ((a : ℝ) - 1) := by
    have h1 : z₁ * ((a - 1) * s) ≤ k - a := Nat.div_mul_le_self _ _
    have h2 : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
    have h3 : (z₁ : ℝ) * (((a : ℝ) - 1) * (s : ℝ)) ≤ R * (s : ℝ) * (n : ℝ) := by
      have hcast : ((z₁ * ((a - 1) * s) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans h1 (Nat.sub_le k a))
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hcast
      exact le_trans hcast h2
    rw [le_div_iff₀ ha1_pos]
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    nlinarith
  have hz1_gt : R * (n : ℝ) / ((a : ℝ) - 1) - 3 < (z₁ : ℝ) := by
    have hk_gt : R * (s : ℝ) * (n : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (R * (s : ℝ) * (n : ℝ)); linarith
    have hdiv : k - a < (z₁ + 1) * ((a - 1) * s) := by
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add (a := k - a) (b := (a - 1) * s) (Nat.mul_pos (by omega) hs_pos)
    have hreal : (k : ℝ) - (a : ℝ) < ((z₁ : ℝ) + 1) * (((a : ℝ) - 1) * (s : ℝ)) := by
      have hcast : ((k - a : ℕ) : ℝ) < (((z₁ + 1) * ((a - 1) * s) : ℕ) : ℝ) := Nat.cast_lt.mpr hdiv
      rw [Nat.cast_sub hk_ge_a] at hcast
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hcast
      exact hcast
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have ha_le_s : (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    have ha1_ge1 : (1 : ℝ) ≤ (a : ℝ) - 1 := by
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    -- R*s*n - 1 - a < (z₁ + 1)*(a-1)*s ⇒ R*n/(a-1) - (1+a)/((a-1)*s) < z₁ + 1 ⇒ R*n/(a-1) - 3 < z₁
    have hbound : (1 + (a : ℝ)) ≤ 2 * (((a : ℝ) - 1) * (s : ℝ)) := by nlinarith
    have h4 : R * (s : ℝ) * (n : ℝ) < ((z₁ : ℝ) + 3) * (((a : ℝ) - 1) * (s : ℝ)) := by linarith
    have h5 : R * (n : ℝ) < ((z₁ : ℝ) + 3) * ((a : ℝ) - 1) := by nlinarith
    have h6 : R * (n : ℝ) / ((a : ℝ) - 1) < (z₁ : ℝ) + 3 := (div_lt_iff₀ ha1_pos).mpr h5
    linarith
  have haz1_lt_n : a * z₁ < n := by
    have h1 : (a : ℝ) * (z₁ : ℝ) ≤ (a : ℝ) * (R * (n : ℝ) / ((a : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hz1_le (Nat.cast_nonneg a)
    have h2 : (a : ℝ) * (R * (n : ℝ) / ((a : ℝ) - 1)) = ((a : ℝ) * R / ((a : ℝ) - 1)) * (n : ℝ) := by ring
    have h3 : (a : ℝ) * (z₁ : ℝ) < (n : ℝ) := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    exact_mod_cast h3
  -- Partition a * z₁ blocks into a disjoint groups A_0, ..., A_{a-1} of size z₁
  let A : Fin a → Finset (Fin n) := fun r =>
    (Finset.univ : Finset (Fin z₁)).image fun t =>
      ⟨r.val * z₁ + t.val, by
        have hr := r.isLt; have ht := t.isLt
        have : r.val * z₁ + t.val < (r.val + 1) * z₁ := by rw [Nat.add_one_mul]; omega
        have : (r.val + 1) * z₁ ≤ a * z₁ := Nat.mul_le_mul_right z₁ hr
        omega⟩
  have hA_card : ∀ r : Fin a, (A r).card = z₁ := fun r => by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => Fin.ext (by have := Fin.mk.inj h; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hA_disj : ∀ r₁ r₂ : Fin a, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases Finset.mem_image.mp hi₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨t₂, _, hEq⟩
    have hval := Fin.mk.inj hEq
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · have : (r₁.val + 1) * z₁ ≤ r₂.val * z₁ := Nat.mul_le_mul_right z₁ hlt
      rw [Nat.add_one_mul] at this; omega
    · have : (r₂.val + 1) * z₁ ≤ r₁.val * z₁ := Nat.mul_le_mul_right z₁ hgt
      rw [Nat.add_one_mul] at this; omega
  -- B j = ⋃_{r ≠ j} A r has size (a - 1) * z₁, and s * (a - 1) * z₁ + a ≤ k
  let B : Fin a → Finset (Fin n) := fun j => (Finset.univ.erase j).biUnion A
  have hB_card : ∀ j : Fin a, (B j).card = (a - 1) * z₁ := by
    intro j
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hA_disj r₁ r₂ hne)]
    simp [hA_card]
  have hB_bud : ∀ j : Fin a, s * (B j).card + a ≤ k := by
    intro j
    rw [hB_card j]
    have h1 : z₁ * ((a - 1) * s) ≤ k - a := Nat.div_mul_le_self _ _
    have h2 : s * ((a - 1) * z₁) = z₁ * ((a - 1) * s) := by ring
    omega
  obtain ⟨f, hf_deg, hf_van, hf_li⟩ := exists_vanishing_indep_polys (s := s) (k := k) γ α a B hB_bud
  -- Pick ℓ distinct scalars in ZMod p: 0, 1, ..., ℓ - 1
  let sc : Fin ℓ → ZMod p := fun u => (u.val : ZMod p)
  have hsc_inj : Function.Injective sc := by
    intro u₁ u₂ h
    have h1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le u₁.isLt hp_ge_ℓ)
    have h2 := ZMod.val_natCast_of_lt (lt_of_lt_of_le u₂.isLt hp_ge_ℓ)
    have hval := congrArg ZMod.val h
    rw [h1, h2] at hval
    exact Fin.ext hval
  -- Messages: msg c = ∑ j, C (sc (c j)) * f j for c : Fin a → Fin ℓ (|Fin a → Fin ℓ| = ℓ^a)
  let msg : (Fin a → Fin ℓ) → Polynomial (ZMod p) := fun c => ∑ j : Fin a, Polynomial.C (sc (c j)) * f j
  have hmsg_deg : ∀ c, msg c ∈ Polynomial.degreeLT (ZMod p) k := fun c =>
    Submodule.sum_mem _ fun j _ => by
      rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hf_deg j)
  have hmsg_inj : Function.Injective msg := by
    intro c₁ c₂ h
    have h0 : ∑ j : Fin a, (sc (c₁ j) - sc (c₂ j)) • f j = 0 := by
      have hsub : msg c₁ - msg c₂ = 0 := sub_eq_zero.mpr h
      rw [← hsub]; simp only [msg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul, map_sub, sub_mul]
    ext j
    have := Fintype.linearIndependent_iff.mp hf_li (fun j => sc (c₁ j) - sc (c₂ j)) h0 j
    exact congrArg Fin.val (hsc_inj (sub_eq_zero.mp this))
  -- Remaining blocks R_blocks = univ \ ⋃ r, A r (size n - a * z₁)
  let U_blocks : Finset (Fin n) := Finset.univ.biUnion A
  have hU_card : U_blocks.card = a * z₁ := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hA_disj r₁ r₂ hne)]; simp [hA_card]
  let R_blocks : Finset (Fin n) := Finset.univ \ U_blocks
  have hR_card : R_blocks.card = n - a * z₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
  let eM : Fin (ℓ ^ a) ≃ (Fin a → Fin ℓ) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let d_rem : ℕ := (ℓ * R_blocks.card) / (ℓ ^ a)
  have hd_le : ∀ _ : Fin (ℓ ^ a), d_rem ≤ R_blocks.card := fun _ => by
    dsimp only [d_rem]
    have h1 : ℓ * R_blocks.card ≤ ℓ ^ a * R_blocks.card := Nat.mul_le_mul_right _ (le_of_lt hℓM)
    exact Nat.div_le_of_le_mul h1
  have hd_sum : ∑ _ : Fin (ℓ ^ a), d_rem ≤ ℓ * R_blocks.card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, d_rem]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨S_rem, hS_rem_card, hS_rem_hits⟩ :=
    round_robin_fill (s := s) γ α ℓ R_blocks (fun m => msg (eM m)) (fun _ => d_rem) hd_le hd_sum
  -- On each A r, list {frsCodeword (C (sc u) * f r) i | u : Fin ℓ} (size ≤ ℓ)
  let Slist : Fin n → Finset (Fin s → ZMod p) := fun i =>
    if hi : ∃ r : Fin a, i ∈ A r then
      let r := Classical.choose hi
      (Finset.univ : Finset (Fin ℓ)).image fun u =>
        frsCodeword (s := s) γ α (Polynomial.C (sc u) * f r) i
    else S_rem i
  have hSlist_card : ∀ i : Fin n, (Slist i).card ≤ ℓ := by
    intro i
    by_cases hi : ∃ r : Fin a, i ∈ A r
    · simp only [Slist, dif_pos hi]
      exact le_trans Finset.card_image_le (by simp)
    · simp only [Slist, dif_neg hi]
      have hiR : i ∈ R_blocks := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ i, fun hmem => ?_⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨r, _, h⟩
        exact hi ⟨r, h⟩
      exact hS_rem_card i hiR
  -- Every message msg (eM m) hits ALL blocks in U_blocks (size a * z₁) plus ≥ d_rem blocks in R_blocks!
  have hhits_ge : ∀ m : Fin (ℓ ^ a),
      a * z₁ + d_rem ≤ frsHitCount (frsCodeword (s := s) γ α (msg (eM m))) Slist := by
    intro m
    let c := eM m
    let R_set : Finset (Fin n) := R_blocks.filter fun i => frsCodeword (s := s) γ α (msg c) i ∈ S_rem i
    have hUR_disj : Disjoint U_blocks R_set := by
      rw [Finset.disjoint_left]
      intro i hiU hiR
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1).2 hiU
    have hsub : U_blocks ∪ R_set ⊆ Finset.univ.filter fun i => frsCodeword (s := s) γ α (msg c) i ∈ Slist i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases Finset.mem_union.mp hi with hiU | hiR
      · rcases Finset.mem_biUnion.mp hiU with ⟨r, _, hir⟩
        have hex : ∃ r' : Fin a, i ∈ A r' := ⟨r, hir⟩
        have hreq : Classical.choose hex = r := by
          by_contra hne
          exact Finset.disjoint_left.mp (hA_disj _ _ hne) (Classical.choose_spec hex) hir
        simp only [Slist, dif_pos hex, hreq]
        refine Finset.mem_image.mpr ⟨c r, Finset.mem_univ _, ?_⟩
        funext t
        change (Polynomial.C (sc (c r)) * f r).eval (γ ^ t.val * α i) =
          (msg c).eval (γ ^ t.val * α i)
        have hsum : (msg c).eval (γ ^ t.val * α i) =
            ∑ j : Fin a, (Polynomial.C (sc (c j)) * f j).eval (γ ^ t.val * α i) :=
          map_sum (Polynomial.evalRingHom (γ ^ t.val * α i)) _ _
        rw [hsum]
        symm
        rw [Finset.sum_eq_single r]
        · intro j _ hne
          rw [Polynomial.eval_mul, Polynomial.eval_C,
            hf_van j i (Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r⟩, hir⟩) t,
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      · have hnotU : ¬ ∃ r : Fin a, i ∈ A r := by
          rintro ⟨r, hir⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1).2
            (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hir⟩)
        simp only [Slist, dif_neg hnotU]
        exact (Finset.mem_filter.mp hiR).2
    have htot := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hUR_disj, hU_card] at htot
    have hR_ge := hS_rem_hits m
    dsimp only [R_set, c] at htot
    change a * z₁ + d_rem ≤ (Finset.univ.filter fun i => frsCodeword (s := s) γ α (msg (eM m)) i ∈ Slist i).card
    omega
  -- Contradict hn₀
  have hLR := hn₀ n (by omega) (ZMod p) γ α hV
  let Mset : Finset (Polynomial (ZMod p)) := Finset.univ.image msg
  have hMset_card : Mset.card = ℓ ^ a := by
    rw [Finset.card_image_of_injective _ hmsg_inj, Finset.card_univ]
    simp
  have hMset_le := hLR Slist hSlist_card Mset
    (fun q hq => by rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩; exact hmsg_deg c)
    (fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩
      have hhit := hhits_ge (eM.symm c)
      rw [eM.apply_symm_apply] at hhit
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := s) γ α (msg c)) Slist
      have hmiss_nat : frsMissCount (frsCodeword (s := s) γ α (msg c)) Slist ≤ n - (a * z₁ + d_rem) := by omega
      have hM_r_pos : (0 : ℝ) < ((ℓ ^ a : ℕ) : ℝ) := by positivity
      have hd_gt : (ℓ : ℝ) * ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) / ((ℓ ^ a : ℕ) : ℝ) - 1 < (d_rem : ℝ) := by
        have h1 : ℓ * R_blocks.card < (d_rem + 1) * (ℓ ^ a) := by
          rw [Nat.add_one_mul]
          exact Nat.lt_div_mul_add (a := ℓ * R_blocks.card) (b := ℓ ^ a) (by omega)
        have hreal : (ℓ : ℝ) * ((R_blocks.card : ℕ) : ℝ) < ((d_rem : ℝ) + 1) * ((ℓ ^ a : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [hR_card, Nat.cast_sub (le_of_lt haz1_lt_n), Nat.cast_mul] at hreal
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_r_pos]; linarith
      have hmiss_le : (frsMissCount (frsCodeword (s := s) γ α (msg c)) Slist : ℝ) ≤
          (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) + 1 := by
        have h1 : (frsMissCount (frsCodeword (s := s) γ α (msg c)) Slist : ℝ) ≤
            (n : ℝ) - ((a : ℝ) * (z₁ : ℝ) + (d_rem : ℝ)) := by
          have : ((frsMissCount (frsCodeword (s := s) γ α (msg c)) Slist + (a * z₁ + d_rem) : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : frsMissCount (frsCodeword (s := s) γ α (msg c)) Slist + (a * z₁ + d_rem) ≤ n)
          push_cast at this; linarith
        linarith [show (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) =
          ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) - (ℓ : ℝ) * ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) / ((ℓ ^ a : ℕ) : ℝ) by ring]
      have h1ml_le1 : 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) ≤ 1 := by
        have : 0 ≤ (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) := by positivity
        linarith
      have h1ml_nonneg : 0 ≤ 1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) := by
        have : (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt hℓM)) (by positivity)
        linarith
      have haz_lb : (a : ℝ) * R / ((a : ℝ) - 1) * (n : ℝ) - 3 * (a : ℝ) < (a : ℝ) * (z₁ : ℝ) := by
        have := mul_lt_mul_of_pos_left hz1_gt ha_pos
        linarith [show (a : ℝ) * (R * (n : ℝ) / ((a : ℝ) - 1) - 3) =
          (a : ℝ) * R / ((a : ℝ) - 1) * (n : ℝ) - 3 * (a : ℝ) by ring]
      have hPhi_mul : (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * ((n : ℝ) - (a : ℝ) * (z₁ : ℝ)) + 1 ≤
          Phi ℓ a R * (n : ℝ) + C := by
        have hstep : (n : ℝ) - (a : ℝ) * (z₁ : ℝ) ≤ (1 - (a : ℝ) * R / ((a : ℝ) - 1)) * (n : ℝ) + 3 * (a : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep h1ml_nonneg
        have hPhi_eq : (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * ((1 - (a : ℝ) * R / ((a : ℝ) - 1)) * (n : ℝ)) =
            Phi ℓ a R * (n : ℝ) := by unfold Phi; ring
        have h3a : (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * (3 * (a : ℝ)) ≤ 3 * (a : ℝ) := by nlinarith
        dsimp only [C]
        linarith
      have hCn : C ≤ (ρ - Phi ℓ a R) * (n : ℝ) := by
        have h1 : (N1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N1 < n)
        have h2 : C / diff_val < (n : ℝ) := lt_trans hN1 h1
        have h3 : C < (n : ℝ) * diff_val := (div_lt_iff₀ hdiff).mp h2
        dsimp only [diff_val] at h3
        linarith
      linarith)
  omega

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
