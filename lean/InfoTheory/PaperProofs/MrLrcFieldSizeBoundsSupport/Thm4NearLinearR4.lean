import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop2LocalElim
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 4: Near-Linear Upper Bound for Locality Four (`r = 4, a = 1, h = 3`)

Formalizes Theorem 4 of `paper/mr-lrc-field-size-bounds/main.tex`:
- Odd-`q` multiplicative cubic determinant identity (characteristic-free for all odd `q`,
  including char 3) giving a collinearity-preserving embedding of the cyclic group `F_qˣ`
  of even order `q - 1` into `PG(2, q)`.
- Even-`q` cyclic curve embedding (taking Waterhouse 1969 Thm. 4.1 as explicit `CITED`
  hypothesis structure per §1.6).
- 10-interval `ZMod M` uniqueness lemma for `3`-AP-free sets.
- `ℤ/2`-lift construction yielding `|S|` compatible complete quadrilaterals in `PG(2, q)`,
  hence `(4g, 4, 3, 1)` MR-LRCs for all `1 ≤ g ≤ |S|`.
- Combination with `CITED` Behrend (1946) giving `q*(4g, 4, 3, 1) ≤ g * exp(O(√(log g)))`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

private def z2LinePred (k : Fin 4) (t : Fin 3) (bt : Bool) : Prop :=
  match k with
  | 0 => (t = 0 ∧ bt = false) ∨ (t = 1 ∧ bt = false) ∨ (t = 2 ∧ bt = false)
  | 1 => (t = 0 ∧ bt = false) ∨ (t = 1 ∧ bt = true) ∨ (t = 2 ∧ bt = true)
  | 2 => (t = 0 ∧ bt = true) ∨ (t = 1 ∧ bt = false) ∨ (t = 2 ∧ bt = true)
  | 3 => (t = 0 ∧ bt = true) ∨ (t = 1 ∧ bt = true) ∨ (t = 2 ∧ bt = false)

private lemma hdec_z2_quad_no3 (a b c : Fin 4) (t : Fin 3) (bt : Bool)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : z2LinePred a t bt) (hb : z2LinePred b t bt) (hc : z2LinePred c t bt) :
    False := by
  have hmem : ∀ k : Fin 4, z2LinePred k t bt →
      k ∈ (match t, bt with
        | 0, false => ({0, 1} : Finset (Fin 4))
        | 0, true => {2, 3}
        | 1, false => {0, 2}
        | 1, true => {1, 3}
        | 2, false => {0, 3}
        | 2, true => {1, 2}) := by
    intro k hk; fin_cases k <;> fin_cases t <;> cases bt <;> simp [z2LinePred] at hk ⊢
  have ha' := hmem a ha; have hb' := hmem b hb; have hc' := hmem c hc
  fin_cases t <;> cases bt <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc';
     rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
       first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc)

open scoped BigOperators Matrix Classical

section OddQCubic

variable {F : Type*} [Field F]

/-- Odd-`q` multiplicative cubic determinant identity (holds in every field, including char 3):
`det [[1, 1, 1], [t₁, t₂, t₃], [t₁^2 - t₁⁻¹, t₂^2 - t₂⁻¹, t₃^2 - t₃⁻¹]] = (1 - (t₁ t₂ t₃)⁻¹)(t₂ - t₁)(t₃ - t₁)(t₃ - t₂)`. -/
theorem thm4_odd_q_cubic_det {t₁ t₂ t₃ : F} (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (h3 : t₃ ≠ 0) :
    Matrix.det ![![(1 : F), 1, 1], ![t₁, t₂, t₃],
      ![t₁ ^ 2 - t₁⁻¹, t₂ ^ 2 - t₂⁻¹, t₃ ^ 2 - t₃⁻¹]] =
    (1 - (t₁ * t₂ * t₃)⁻¹) * (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) := by
  rw [Matrix.det_fin_three ![![(1 : F), 1, 1], ![t₁, t₂, t₃],
    ![t₁ ^ 2 - t₁⁻¹, t₂ ^ 2 - t₂⁻¹, t₃ ^ 2 - t₃⁻¹]]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h1, h2, h3]
  ring

/-- Three points of `PG(2, F)` are collinear iff they all lie on a common line `ℓ : PGHyperplane 2 F`. -/
def AreCollinear (p₁ p₂ p₃ : PGPoint 2 F) : Prop :=
  ∃ ℓ : PGHyperplane 2 F, p₁.1 ≤ ℓ.1 ∧ p₂.1 ≤ ℓ.1 ∧ p₃.1 ≤ ℓ.1

/-- Collinearity of three 1-dim subspaces spanned by `v₁, v₂, v₃ ∈ F^3` is equivalent to
vanishing of the `3 × 3` determinant with columns `v₁, v₂, v₃`. -/
lemma areCollinear_iff_det_eq_zero {v₁ v₂ v₃ : Fin 3 → F}
    (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) (h3 : v₃ ≠ 0) :
    AreCollinear ⟨Submodule.span F {v₁}, finrank_span_singleton h1⟩
                 ⟨Submodule.span F {v₂}, finrank_span_singleton h2⟩
                 ⟨Submodule.span F {v₃}, finrank_span_singleton h3⟩ ↔
    Matrix.det (Matrix.of fun row (col : Fin 3) => ![v₁, v₂, v₃] col row) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun row col => ![v₁, v₂, v₃] col row
  let S : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![v₁, v₂, v₃])
  have hcol_iff : AreCollinear ⟨Submodule.span F {v₁}, finrank_span_singleton h1⟩
      ⟨Submodule.span F {v₂}, finrank_span_singleton h2⟩
      ⟨Submodule.span F {v₃}, finrank_span_singleton h3⟩ ↔ Module.finrank F S ≤ 2 := by
    constructor
    · rintro ⟨ℓ, hl1, hl2, hl3⟩
      have hSle : S ≤ ℓ.1 := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hl1 (Submodule.subset_span (Set.mem_singleton _))
        · exact hl2 (Submodule.subset_span (Set.mem_singleton _))
        · exact hl3 (Submodule.subset_span (Set.mem_singleton _))
      have := Submodule.finrank_mono hSle
      rwa [ℓ.2] at this
    · intro hle
      have horth_pos : 0 < Module.finrank F (dotOrth S) := by rw [finrank_dotOrth_eq_sub]; omega
      have horth_ne : dotOrth S ≠ ⊥ := by intro h; rw [h, finrank_bot] at horth_pos; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨n, hn_mem, hn_ne⟩
      let ℓ : PGHyperplane 2 F := ⟨dotOrth (Submodule.span F {n}), by
        rw [finrank_dotOrth_eq_sub, finrank_span_singleton hn_ne]⟩
      have hSle : S ≤ ℓ.1 := by
        have h1' : Submodule.span F {n} ≤ dotOrth S := by
          rw [Submodule.span_singleton_le_iff_mem]; exact hn_mem
        have := dotOrth_antitone h1'
        rwa [dotOrth_dotOrth] at this
      refine ⟨ℓ, ?_, ?_, ?_⟩
      · rw [Submodule.span_singleton_le_iff_mem]; exact hSle (Submodule.subset_span ⟨0, rfl⟩)
      · rw [Submodule.span_singleton_le_iff_mem]; exact hSle (Submodule.subset_span ⟨1, rfl⟩)
      · rw [Submodule.span_singleton_le_iff_mem]; exact hSle (Submodule.subset_span ⟨2, rfl⟩)
  rw [hcol_iff]
  -- `finrank S ≤ 2 ↔ ¬ LinearIndependent F ![v₁, v₂, v₃] ↔ M.det = 0`
  have hli_iff_det : LinearIndependent F ![v₁, v₂, v₃] ↔ M.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    -- `IsUnit M ↔ LinearMap.ker M.mulVecLin = ⊥ ↔ LinearIndependent F ![v₁, v₂, v₃]`
    have hker : LinearMap.ker M.mulVecLin = ⊥ ↔ LinearIndependent F ![v₁, v₂, v₃] := by
      rw [Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
      constructor
      · intro h c hc
        have hc0 : c = 0 := h c (by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext row
          have h0 := congrFun hc row
          simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h0)
        intro i; rw [hc0]; rfl
      · intro h c hc
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
        ext i
        exact h c (by
          ext row
          have h0 := congrFun hc row
          simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h0) i
    rw [← hker]
    constructor
    · intro hbot
      have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hbij : Function.Bijective M.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let e := LinearEquiv.ofBijective M.mulVecLin hbij
      let B := LinearMap.toMatrix' e.symm.toLinearMap
      refine ⟨⟨M, B, ?_, ?_⟩, rfl⟩
      · apply Matrix.toLin'.injective; refine LinearMap.ext fun w => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']; exact e.apply_symm_apply w
      · apply Matrix.toLin'.injective; refine LinearMap.ext fun w => ?_
        simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
          B, Matrix.toLin'_toMatrix']; exact e.symm_apply_apply w
    · rintro ⟨U, hU⟩
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have h1' : (U.inv : Matrix _ _ F).mulVec (M.mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, ← hU, U.inv_val, Matrix.one_mulVec] at h1'
  have hle2_iff : Module.finrank F S ≤ 2 ↔ ¬ LinearIndependent F ![v₁, v₂, v₃] := by
    constructor
    · intro hle hli
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hle; omega
    · intro hnotli
      have hle3 : Module.finrank F S ≤ 3 := by simpa using Submodule.finrank_le S
      by_contra hgt
      have h3eq : Module.finrank F S = 3 := by omega
      have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3eq, Module.finrank_fin_fun])
      exact hnotli (linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm) (by simp))
  rw [hle2_iff, hli_iff_det, not_not]

/-- A collinearity-preserving embedding of a finite cyclic group `ZMod (2 * M)` into `PG(2, F)`:
injective `φ : ZMod (2 * M) → PGPoint 2 F` such that three distinct elements are collinear
if and only if they sum to `0` in `ZMod (2 * M)`. -/
structure CyclicCurveEmbedding (F : Type*) [Field F] (M : ℕ) where
  phi : ZMod (2 * M) → PGPoint 2 F
  inj : Function.Injective phi
  collinear_iff : ∀ x y z : ZMod (2 * M), x ≠ y → x ≠ z → y ≠ z →
    (AreCollinear (phi x) (phi y) (phi z) ↔ x + y + z = 0)

/-- **Theorem 4 (Case 1: Odd `q`)**: Every finite field `F` of odd order `q = 2M + 1` admits a
`CyclicCurveEmbedding F M` via `t ↦ [1 : t : t^2 - t⁻¹]` on `Fˣ ≅ ZMod (2M)`. -/
theorem thm4_odd_q_embedding [Fintype F] {M : ℕ} (hM : 1 ≤ M)
    (hcard : Fintype.card F = 2 * M + 1) :
    Nonempty (CyclicCurveEmbedding F M) := by
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have hcardU : Fintype.card Fˣ = 2 * M := by
    rw [Fintype.card_units, hcard]; omega
  -- `Fˣ` is cyclic of order `2 * M`, so `Fˣ ≃* Multiplicative (ZMod (2 * M))`!
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  have hord : orderOf g = 2 * M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  -- Map `k : ZMod (2 * M)` to `g ^ k.val : Fˣ`
  let ψ : ZMod (2 * M) → Fˣ := fun k => g ^ k.val
  have hψ_add : ∀ x y : ZMod (2 * M), ψ (x + y) = ψ x * ψ y := by
    intro x y
    dsimp [ψ]
    rw [ZMod.val_add, ← pow_add]
    have hpow : g ^ (2 * M) = 1 := hord ▸ pow_orderOf_eq_one g
    have hmod : g ^ ((x.val + y.val) % (2 * M)) = g ^ (x.val + y.val) := by
      conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) (2 * M), pow_add, pow_mul, hpow,
        one_pow, one_mul]
    exact hmod
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    dsimp [ψ] at hxy
    have h1 : x.val = y.val := by
      have hdiv : (orderOf g : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_natCast, zpow_natCast, hxy, mul_inv_cancel]
      rw [hord] at hdiv
      have hx : (x.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt x
      have hy : (y.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt y
      rcases hdiv with ⟨k, hk⟩
      push_cast at hk
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    exact (ZMod.val_injective (2 * M)) h1
  -- Embed `t ∈ Fˣ` via `v(t) = ![1, t, t^2 - t⁻¹]`
  let vec : Fˣ → (Fin 3 → F) := fun u => ![(1 : F), u.1, u.1 ^ 2 - u.1⁻¹]
  have hvec_ne : ∀ u : Fˣ, vec u ≠ 0 := fun u h0 =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [vec] using congrFun h0 0)
  let phi : ZMod (2 * M) → PGPoint 2 F := fun k =>
    ⟨Submodule.span F {vec (ψ k)}, finrank_span_singleton (hvec_ne (ψ k))⟩
  refine ⟨⟨phi, ?_, ?_⟩⟩
  · -- Injectivity of `phi`
    intro x y hxy
    apply hψ_inj
    have hmem : vec (ψ x) ∈ Submodule.span F {vec (ψ y)} := by
      have hsub := congrArg Subtype.val hxy
      dsimp [phi] at hsub
      rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have h0 : α = 1 := by simpa [vec] using congrFun hα 0
    have h1 : (ψ y).1 = (ψ x).1 := by simpa [vec, h0] using congrFun hα 1
    exact Units.ext h1.symm
  · -- Collinearity iff `x + y + z = 0`
    intro x y z hxy hxz hyz
    rw [areCollinear_iff_det_eq_zero (hvec_ne (ψ x)) (hvec_ne (ψ y)) (hvec_ne (ψ z))]
    have hmat : Matrix.of (fun row (col : Fin 3) => ![vec (ψ x), vec (ψ y), vec (ψ z)] col row) =
        ![![(1 : F), 1, 1], ![(ψ x).1, (ψ y).1, (ψ z).1],
          ![(ψ x).1 ^ 2 - (ψ x).1⁻¹, (ψ y).1 ^ 2 - (ψ y).1⁻¹, (ψ z).1 ^ 2 - (ψ z).1⁻¹]] := by
      ext row col; fin_cases row <;> fin_cases col <;> rfl
    rw [hmat, thm4_odd_q_cubic_det (ψ x).ne_zero (ψ y).ne_zero (ψ z).ne_zero]
    have hne1 : (ψ y).1 - (ψ x).1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (hψ_inj (Units.ext h.symm))
    have hne2 : (ψ z).1 - (ψ x).1 ≠ 0 := sub_ne_zero.mpr fun h => hxz (hψ_inj (Units.ext h.symm))
    have hne3 : (ψ z).1 - (ψ y).1 ≠ 0 := sub_ne_zero.mpr fun h => hyz (hψ_inj (Units.ext h.symm))
    simp only [mul_eq_zero, hne1, hne2, hne3, or_false]
    rw [sub_eq_zero, eq_comm, inv_eq_one]
    have hprod : ((ψ x).1 * (ψ y).1 * (ψ z).1 = 1) ↔ ψ (x + y + z) = ψ 0 := by
      rw [hψ_add, hψ_add, hψ_zero, Units.ext_iff]; rfl
    rw [hprod]
    exact ⟨fun h => hψ_inj h, fun h => by rw [h]⟩

/-- Explicit `CITED` hypothesis structure for Waterhouse (1969) Thm. 4.1 (even `q = 2^k, k ≥ 2`):
existence of a trace-1 ordinary Weierstrass elliptic curve `E(F_{2^k}) ≅ ZMod (2^k)` embedded
into `PG(2, F_{2^k})` with collinearity equal to zero-sum. -/
structure Waterhouse69_EvenQ_CyclicCurve : Prop where
  exists_embedding : ∀ (F : Type) [Field F] [Fintype F] (M : ℕ),
    2 ≤ M → Fintype.card F = 2 * M → Even (Fintype.card F) →
    Nonempty (CyclicCurveEmbedding F M)

end OddQCubic

section Z2LiftConstruction

/-- A `3`-AP-free subset `S ⊆ {1, ..., N}`: `s₁ + s₂ = 2 s₃ → s₁ = s₂ ∧ s₂ = s₃`. -/
def Is3APFree (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ s ∈ S, 1 ≤ s ∧ s ≤ N) ∧
  (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₂ ∧ s₂ = s₃)

/-- **Theorem 4 (10-interval `ZMod M` uniqueness lemma)**:
For `M ≥ 200`, `N = M / 200`, and a `3`-AP-free set `S ⊆ {1, ..., N}`, the residues
`a_s = 10N + s`, `b_s = 30N + s`, `c_s = -40N - 2s` in `ZMod M` are `3|S|` distinct elements
whose ONLY zero-sum triples (among all triples from the union, with repetitions allowed)
are permutations of `(a_s, b_s, c_s)` for a single `s ∈ S`. -/
def intervalRep (N : ℕ) (tag : Fin 3) (s : ℕ) : ℤ :=
  match tag with
  | 0 => 10 * (N : ℤ) + (s : ℤ)
  | 1 => 30 * (N : ℤ) + (s : ℤ)
  | 2 => -(40 * (N : ℤ)) - 2 * (s : ℤ)

lemma intervalRep_bounds {N : ℕ} (hN : 1 ≤ N) {tag : Fin 3} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    match tag with
    | 0 => 10 * (N : ℤ) + 1 ≤ intervalRep N tag s ∧ intervalRep N tag s ≤ 11 * (N : ℤ)
    | 1 => 30 * (N : ℤ) + 1 ≤ intervalRep N tag s ∧ intervalRep N tag s ≤ 31 * (N : ℤ)
    | 2 => -(42 * (N : ℤ)) ≤ intervalRep N tag s ∧ intervalRep N tag s ≤ -(40 * (N : ℤ)) - 2 := by
  fin_cases tag <;> dsimp [intervalRep] <;> omega

lemma intervalRep_injective_mod {M : ℕ} (hM : 200 ≤ M) {S : Finset ℕ}
    (hS : Is3APFree (M / 200) S) :
    let N := M / 200
    ∀ (t₁ t₂ : Fin 3) (s₁ s₂ : ℕ), s₁ ∈ S → s₂ ∈ S →
      ((intervalRep N t₁ s₁ : ZMod M) = (intervalRep N t₂ s₂ : ZMod M)) → t₁ = t₂ ∧ s₁ = s₂ := by
  intro N t₁ t₂ s₁ s₂ hs1 hs2 heq
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hMN : 200 * N ≤ M := Nat.mul_div_le M 200
  have h1 := hS.1 s₁ hs1
  have h2 := hS.1 s₂ hs2
  have hmod : (M : ℤ) ∣ (intervalRep N t₁ s₁ - intervalRep N t₂ s₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr heq
  rcases hmod with ⟨k, hk⟩
  -- Both `intervalRep` values lie in `[-42N, 31N]`, so their difference has `|diff| ≤ 73N < 200N ≤ M`, forcing `k = 0`!
  have hbd1 : -(42 * (N : ℤ)) ≤ intervalRep N t₁ s₁ ∧ intervalRep N t₁ s₁ ≤ 31 * (N : ℤ) := by
    fin_cases t₁ <;> dsimp [intervalRep] <;> omega
  have hbd2 : -(42 * (N : ℤ)) ≤ intervalRep N t₂ s₂ ∧ intervalRep N t₂ s₂ ≤ 31 * (N : ℤ) := by
    fin_cases t₂ <;> dsimp [intervalRep] <;> omega
  have hk0 : k = 0 := by
    by_contra hknz
    have habs : (M : ℤ) ≤ |((M : ℤ) * k)| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ M)]
      have h1' : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
      nlinarith
    rw [← hk] at habs
    have hdiff_le : |intervalRep N t₁ s₁ - intervalRep N t₂ s₂| ≤ 73 * (N : ℤ) := by
      rw [abs_le]; omega
    omega
  rw [hk0, mul_zero] at hk
  have heqZ : intervalRep N t₁ s₁ = intervalRep N t₂ s₂ := sub_eq_zero.mp hk
  fin_cases t₁ <;> fin_cases t₂ <;> dsimp [intervalRep] at heqZ <;> omega

lemma intervalRep_zero_sum_unique {M : ℕ} (hM : 200 ≤ M) {S : Finset ℕ}
    (hS : Is3APFree (M / 200) S) :
    let N := M / 200
    ∀ (t₁ t₂ t₃ : Fin 3) (s₁ s₂ s₃ : ℕ), s₁ ∈ S → s₂ ∈ S → s₃ ∈ S →
      ((intervalRep N t₁ s₁ + intervalRep N t₂ s₂ + intervalRep N t₃ s₃ : ℤ) : ZMod M) = 0 →
      (t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃) ∧ s₁ = s₂ ∧ s₂ = s₃ := by
  intro N t₁ t₂ t₃ s₁ s₂ s₃ hs1 hs2 hs3 hzero
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hMN : 200 * N ≤ M := Nat.mul_div_le M 200
  have h1 := hS.1 s₁ hs1
  have h2 := hS.1 s₂ hs2
  have h3 := hS.1 s₃ hs3
  have hmod : (M : ℤ) ∣ (intervalRep N t₁ s₁ + intervalRep N t₂ s₂ + intervalRep N t₃ s₃) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  rcases hmod with ⟨k, hk⟩
  have hbd : ∀ t s, 1 ≤ s → s ≤ N → -(42 * (N : ℤ)) ≤ intervalRep N t s ∧ intervalRep N t s ≤ 31 * (N : ℤ) := by
    intro t s _ _; fin_cases t <;> dsimp [intervalRep] <;> omega
  have hb1 := hbd t₁ s₁ h1.1 h1.2
  have hb2 := hbd t₂ s₂ h2.1 h2.2
  have hb3 := hbd t₃ s₃ h3.1 h3.2
  have hk0 : k = 0 := by
    by_contra hknz
    have habs : (M : ℤ) ≤ |((M : ℤ) * k)| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ M)]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
      nlinarith
    rw [← hk] at habs
    have hsum_le : |intervalRep N t₁ s₁ + intervalRep N t₂ s₂ + intervalRep N t₃ s₃| ≤ 126 * (N : ℤ) := by
      rw [abs_le]; omega
    omega
  rw [hk0, mul_zero] at hk
  -- Now `intervalRep N t₁ s₁ + intervalRep N t₂ s₂ + intervalRep N t₃ s₃ = 0` in `ℤ`!
  -- Check all 27 ordered triples `(t₁, t₂, t₃)`: the 21 non-permutation triples fail by `omega`,
  -- and the 6 permutations of `(0, 1, 2)` give `s_a + s_b = 2 * s_c`, solved by `hS.2`!
  have h3ap12 := hS.2 s₁ hs1 s₂ hs2 s₃ hs3
  have h3ap13 := hS.2 s₁ hs1 s₃ hs3 s₂ hs2
  have h3ap23 := hS.2 s₂ hs2 s₃ hs3 s₁ hs1
  fin_cases t₁ <;> fin_cases t₂ <;> fin_cases t₃ <;> dsimp [intervalRep] at hk
  all_goals
    first
    | omega
    | (refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩;
       first
       | (have := h3ap12 (by omega); omega)
       | (have := h3ap13 (by omega); omega)
       | (have := h3ap23 (by omega); omega))

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (`ℤ/2`-lift construction)**:
Given a `CyclicCurveEmbedding F M` with `M ≥ 200` and a `3`-AP-free set `S ⊆ {1, ..., M/200}`,
there exists a `(4g, 4, 3, 1)` MR-LRC over `F` for every `1 ≤ g ≤ |S|`. -/
theorem thm4_z2_lift_construction {F : Type*} [Field F] {M : ℕ} (hM : 200 ≤ M)
    (emb : CyclicCurveEmbedding F M) {S : Finset ℕ} (hS : Is3APFree (M / 200) S)
    {g : ℕ} (hg1 : 1 ≤ g) (hgS : g ≤ S.card) :
    ∃ (L : Fin g → Matrix (Fin 1) (Fin 4) F) (G : Fin g → Matrix (Fin 3) (Fin 4) F),
      IsMRLRC L G := by
  by_cases hg_eq1 : g = 1
  · -- Boundary case `g = 1`: single affinely independent quadruple `(0, e₁, e₂, e₃)` with `L_0 = (1, 1, 1, 1)`!
    subst hg_eq1
    let v : Fin 4 → (Fin 3 → F) := ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
    refine ⟨allOnesLocal 1 4, fun _ => Matrix.of fun t j => v j t, ?_⟩
    intro E hE x hx_supp hx_mul
    rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
    rcases hx_mul with ⟨hL, hG⟩
    have hsum : x (0, 0) + x (0, 1) + x (0, 2) + x (0, 3) = 0 := by
      have := congrFun (hL 0) 0
      simpa [allOnesLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using this
    have hx1 : x (0, 1) = 0 := by
      have := congrFun hG 0
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] using this
    have hx2 : x (0, 2) = 0 := by
      have := congrFun hG 1
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] using this
    have hx3 : x (0, 3) = 0 := by
      have := congrFun hG 2
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] using this
    have hx0 : x (0, 0) = 0 := by rw [hx1, hx2, hx3] at hsum; simpa using hsum
    ext ⟨i, j⟩
    fin_cases i; fin_cases j <;> assumption
  · -- Main case `g ≥ 2`: apply Proposition 2(b) via the `ℤ/2`-lift of `g` elements of `S`!
    have hg2 : 2 ≤ g := by omega
    rw [prop2b_complete_quad_duality hg2]
    -- Choose `g` distinct elements of `S`
    rcases Finset.exists_subset_card_eq hgS with ⟨S', hS'sub, hS'card⟩
    have heS' : Nonempty (Fin g ≃ S') := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hS'card.symm
    rcases heS' with ⟨eS'⟩
    let sVal : Fin g → ℕ := fun i => (eS' i).1
    have hsVal_mem : ∀ i : Fin g, sVal i ∈ S := fun i => hS'sub (eS' i).2
    have hsVal_inj : Function.Injective sVal := fun i j h => eS'.injective (Subtype.ext h)
    let N := M / 200
    -- Projection `π : ZMod (2 * M) →+ ZMod M` and order-2 element `T = (M : ZMod (2 * M))`
    let π : ZMod (2 * M) →+ ZMod M := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
    let T : ZMod (2 * M) := (M : ZMod (2 * M))
    haveI : NeZero (2 * M) := ⟨by omega⟩
    have hT_ne0 : T ≠ 0 := by
      intro h0
      have hdvd : 2 * M ∣ M := (ZMod.natCast_eq_zero_iff M (2 * M)).mp h0
      have hle : 2 * M ≤ M := Nat.le_of_dvd (by omega) hdvd
      omega
    have hT_add : T + T = 0 := by
      dsimp [T]
      rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    have hπT : π T = 0 := by
      dsimp [π, T]; simp [map_natCast]
    have hπ_int : ∀ z : ℤ, π (z : ZMod (2 * M)) = (z : ZMod M) := fun z => by
      simp [π, map_intCast]
    -- Lift `(A_i, B_i, C_i) ∈ ZMod (2 * M)` directly by casting `intervalRep N 0/1/2 (sVal i)`!
    -- Wait: `intervalRep N 0 s + intervalRep N 1 s + intervalRep N 2 s = 0` ALREADY holds in `ℤ`,
    -- so casting directly to `ZMod (2 * M)` gives `A_i + B_i + C_i = 0` automatically!!
    let lift : Fin g → Fin 3 → ZMod (2 * M) := fun i tag => (intervalRep N tag (sVal i) : ZMod (2 * M))
    have hlift_sum : ∀ i : Fin g, lift i 0 + lift i 1 + lift i 2 = 0 := by
      intro i
      dsimp [lift, intervalRep]
      push_cast
      ring
    -- All `6g` lifted points `lift i tag + ε * T` (`i : Fin g, tag : Fin 3, ε : Bool`) are pairwise distinct!
    have hpt_inj : ∀ (i₁ i₂ : Fin g) (t₁ t₂ : Fin 3) (b₁ b₂ : Bool),
        lift i₁ t₁ + (if b₁ then T else 0) = lift i₂ t₂ + (if b₂ then T else 0) →
        i₁ = i₂ ∧ t₁ = t₂ ∧ b₁ = b₂ := by
      intro i₁ i₂ t₁ t₂ b₁ b₂ heq
      have hproj : π (lift i₁ t₁ + (if b₁ then T else 0)) = π (lift i₂ t₂ + (if b₂ then T else 0)) :=
        congrArg π heq
      rw [map_add, map_add] at hproj
      have hT0 : ∀ b : Bool, π (if b then T else 0) = 0 := fun b => by cases b <;> simp [hπT]
      rw [hT0 b₁, hT0 b₂, add_zero, add_zero, hπ_int, hπ_int] at hproj
      have ⟨ht, hs⟩ := intervalRep_injective_mod hM hS t₁ t₂ (sVal i₁) (sVal i₂)
        (hsVal_mem i₁) (hsVal_mem i₂) hproj
      have hi : i₁ = i₂ := hsVal_inj hs
      subst hi ht
      have hb : (if b₁ then T else 0) = (if b₂ then T else 0) := add_left_cancel heq
      cases b₁ <;> cases b₂
      · exact ⟨rfl, rfl, rfl⟩
      · simp at hb; exact absurd hb.symm hT_ne0
      · simp at hb; exact absurd hb hT_ne0
      · exact ⟨rfl, rfl, rfl⟩
    -- Uniqueness of zero-sum triples among all `6g` points:
    have hzero_sum : ∀ (i₁ i₂ i₃ : Fin g) (t₁ t₂ t₃ : Fin 3) (b₁ b₂ b₃ : Bool),
        (lift i₁ t₁ + (if b₁ then T else 0)) +
        (lift i₂ t₂ + (if b₂ then T else 0)) +
        (lift i₃ t₃ + (if b₃ then T else 0)) = 0 →
        (t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃) ∧ i₁ = i₂ ∧ i₂ = i₃ ∧
        ((if b₁ then T else 0) + (if b₂ then T else 0) + (if b₃ then T else 0) = 0) := by
      intro i₁ i₂ i₃ t₁ t₂ t₃ b₁ b₂ b₃ hsum
      have hproj : π ((lift i₁ t₁ + (if b₁ then T else 0)) +
          (lift i₂ t₂ + (if b₂ then T else 0)) +
          (lift i₃ t₃ + (if b₃ then T else 0))) = 0 := by rw [hsum, map_zero]
      have hT0 : ∀ b : Bool, π (if b then T else 0) = 0 := fun b => by cases b <;> simp [hπT]
      simp only [map_add, hT0, add_zero, hπ_int] at hproj
      have hproj' : ((intervalRep N t₁ (sVal i₁) + intervalRep N t₂ (sVal i₂) +
          intervalRep N t₃ (sVal i₃) : ℤ) : ZMod M) = 0 := by
        dsimp [lift] at hproj
        rw [hπ_int, hπ_int, hπ_int] at hproj
        push_cast; exact hproj
      have ⟨ht_ne, hs12, hs23⟩ := intervalRep_zero_sum_unique hM hS t₁ t₂ t₃
        (sVal i₁) (sVal i₂) (sVal i₃) (hsVal_mem i₁) (hsVal_mem i₂) (hsVal_mem i₃) hproj'
      have hi12 : i₁ = i₂ := hsVal_inj hs12
      have hi23 : i₂ = i₃ := hsVal_inj hs23
      subst hi12 hi23
      refine ⟨ht_ne, rfl, rfl, ?_⟩
      -- Since `t₁, t₂, t₃` is a permutation of `0, 1, 2`, `lift i₁ t₁ + lift i₁ t₂ + lift i₁ t₃ = 0`!
      have hl0 : lift i₁ t₁ + lift i₁ t₂ + lift i₁ t₃ = 0 := by
        have hbase := hlift_sum i₁
        fin_cases t₁ <;> fin_cases t₂ <;> fin_cases t₃ <;>
          first
          | exact absurd rfl ht_ne.1
          | exact absurd rfl ht_ne.2.1
          | exact absurd rfl ht_ne.2.2
          | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination hbase)
      linear_combination hsum - hl0
    -- Helper: unique line through two distinct points `p ≠ q` in `PG(2, F)` is `p.1 ⊔ q.1`!
    have hline_dim : ∀ p q : PGPoint 2 F, p ≠ q → Module.finrank F ↥(p.1 ⊔ q.1) = 2 := by
      intro p q hpq
      have hinf : p.1 ⊓ q.1 = ⊥ := by
        by_contra hne
        have hpos : 0 < Module.finrank F ↥(p.1 ⊓ q.1) := by
          rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hv0⟩
          have hle : Submodule.span F {v} ≤ p.1 ⊓ q.1 := by
            rw [Submodule.span_singleton_le_iff_mem]; exact hv
          have h1 : 1 ≤ Module.finrank F ↥(p.1 ⊓ q.1) := by
            have := Submodule.finrank_mono hle
            rwa [finrank_span_singleton hv0] at this
          omega
        have hle1 : Module.finrank F ↥(p.1 ⊓ q.1) ≤ 1 := by
          have := Submodule.finrank_mono (inf_le_left (a := p.1) (b := q.1)); rwa [p.2] at this
        have heq1 : Module.finrank F ↥(p.1 ⊓ q.1) = 1 := by omega
        have hp1 : p.1 ⊓ q.1 = p.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq1, p.2])
        have hq1 : p.1 ⊓ q.1 = q.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq1, q.2])
        exact hpq (Subtype.ext (hp1.symm.trans hq1))
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
      rw [hinf, finrank_bot, add_zero, p.2, q.2] at h1
      exact h1
    -- For each group `i : Fin g`, define the 4 face lines `L_{i, 0..3}`:
    --   0: {A, B, C}, 1: {A, B + T, C + T}, 2: {A + T, B, C + T}, 3: {A + T, B + T, C}
    -- Represented by spanning two of their 3 points:
    let ptOf : Fin g → Fin 3 → Bool → ZMod (2 * M) := fun i t b => lift i t + (if b then T else 0)
    have hpt_ne : ∀ (i : Fin g) (t₁ t₂ : Fin 3) (b₁ b₂ : Bool), t₁ ≠ t₂ →
        emb.phi (ptOf i t₁ b₁) ≠ emb.phi (ptOf i t₂ b₂) := fun i t₁ t₂ b₁ b₂ hne heq =>
      hne (hpt_inj i i t₁ t₂ b₁ b₂ (emb.inj heq)).2.1
    let lineOf : Fin g → Fin 4 → PGHyperplane 2 F := fun i k =>
      match k with
      | 0 => ⟨(emb.phi (ptOf i 0 false)).1 ⊔ (emb.phi (ptOf i 1 false)).1,
              hline_dim _ _ (hpt_ne i 0 1 false false (by decide))⟩
      | 1 => ⟨(emb.phi (ptOf i 0 false)).1 ⊔ (emb.phi (ptOf i 1 true)).1,
              hline_dim _ _ (hpt_ne i 0 1 false true (by decide))⟩
      | 2 => ⟨(emb.phi (ptOf i 0 true)).1 ⊔ (emb.phi (ptOf i 1 false)).1,
              hline_dim _ _ (hpt_ne i 0 1 true false (by decide))⟩
      | 3 => ⟨(emb.phi (ptOf i 0 true)).1 ⊔ (emb.phi (ptOf i 1 true)).1,
              hline_dim _ _ (hpt_ne i 0 1 true true (by decide))⟩
    -- Every line `lineOf i k` contains its 3rd designated point (by `emb.collinear_iff`)!
    have hthird_on : ∀ (i : Fin g) (b0 b1 b2 : Bool),
        ((if b0 then T else 0) + (if b1 then T else 0) + (if b2 then T else 0) = 0) →
        (emb.phi (ptOf i 2 b2)).1 ≤ (emb.phi (ptOf i 0 b0)).1 ⊔ (emb.phi (ptOf i 1 b1)).1 := by
      intro i b0 b1 b2 hb
      have hcol : AreCollinear (emb.phi (ptOf i 0 b0)) (emb.phi (ptOf i 1 b1)) (emb.phi (ptOf i 2 b2)) := by
        rw [emb.collinear_iff _ _ _
          (fun h => (by decide : (0 : Fin 3) ≠ 1) (hpt_inj i i 0 1 b0 b1 h).2.1)
          (fun h => (by decide : (0 : Fin 3) ≠ 2) (hpt_inj i i 0 2 b0 b2 h).2.1)
          (fun h => (by decide : (1 : Fin 3) ≠ 2) (hpt_inj i i 1 2 b1 b2 h).2.1)]
        linear_combination hlift_sum i + hb
      rcases hcol with ⟨ℓ, h0, h1, h2⟩
      have heq : (emb.phi (ptOf i 0 b0)).1 ⊔ (emb.phi (ptOf i 1 b1)).1 = ℓ.1 :=
        Submodule.eq_of_le_of_finrank_eq (sup_le h0 h1)
          (by rw [hline_dim _ _ (hpt_ne i 0 1 b0 b1 (by decide)), ℓ.2])
      rwa [heq]
    -- Helper: any two distinct lines `lineOf i a`, `lineOf i b` intersect in their shared designated point `emb.phi (ptOf i t b)`!
    have hinter_eq : ∀ (i : Fin g) (a b : Fin 4) (hab : a ≠ b) (t : Fin 3) (bt : Bool),
        (emb.phi (ptOf i t bt)).1 ≤ (lineOf i a).1 →
        (emb.phi (ptOf i t bt)).1 ≤ (lineOf i b).1 →
        (lineOf i a).1 ≠ (lineOf i b).1 →
        (lineOf i a).1 ⊓ (lineOf i b).1 = (emb.phi (ptOf i t bt)).1 := by
      intro i a b _ t bt hta htb hne
      have hsup : (lineOf i a).1 ⊔ (lineOf i b).1 = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hgt : 2 < Module.finrank F ↥((lineOf i a).1 ⊔ (lineOf i b).1) := by
          by_contra hle; push Not at hle
          have h1 : (lineOf i a).1 = (lineOf i a).1 ⊔ (lineOf i b).1 :=
            Submodule.eq_of_le_of_finrank_eq le_sup_left (by
              have hm := Submodule.finrank_mono (le_sup_left : (lineOf i a).1 ≤ (lineOf i a).1 ⊔ (lineOf i b).1)
              rw [(lineOf i a).2] at hm ⊢; omega)
          have h2 : (lineOf i b).1 = (lineOf i a).1 ⊔ (lineOf i b).1 :=
            Submodule.eq_of_le_of_finrank_eq le_sup_right (by
              have hm := Submodule.finrank_mono (le_sup_right : (lineOf i b).1 ≤ (lineOf i a).1 ⊔ (lineOf i b).1)
              rw [(lineOf i b).2] at hm ⊢; omega)
          exact hne (h1.trans h2.symm)
        have hle' : Module.finrank F ↥((lineOf i a).1 ⊔ (lineOf i b).1) ≤ 3 := by
          simpa using Submodule.finrank_le ((lineOf i a).1 ⊔ (lineOf i b).1)
        rw [Module.finrank_fin_fun]; omega
      have hdim : Module.finrank F ↥((lineOf i a).1 ⊓ (lineOf i b).1) = 1 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (lineOf i a).1 (lineOf i b).1
        rw [hsup, finrank_top, Module.finrank_fin_fun, (lineOf i a).2, (lineOf i b).2] at h1
        omega
      symm
      exact Submodule.eq_of_le_of_finrank_eq (le_inf hta htb) (by rw [(emb.phi _).2, hdim])
    -- Key incidence lemma: if `emb.phi (ptOf j t bt) ≤ lineOf i k`, then `j = i` and `(t, bt)` is one of the 3 points of `lineOf i k`!
    have hon_line_iff : ∀ (i j : Fin g) (k : Fin 4) (t : Fin 3) (bt : Bool),
        (emb.phi (ptOf j t bt)).1 ≤ (lineOf i k).1 →
        j = i ∧
        match k with
        | 0 => (t = 0 ∧ bt = false) ∨ (t = 1 ∧ bt = false) ∨ (t = 2 ∧ bt = false)
        | 1 => (t = 0 ∧ bt = false) ∨ (t = 1 ∧ bt = true) ∨ (t = 2 ∧ bt = true)
        | 2 => (t = 0 ∧ bt = true) ∨ (t = 1 ∧ bt = false) ∨ (t = 2 ∧ bt = true)
        | 3 => (t = 0 ∧ bt = true) ∨ (t = 1 ∧ bt = true) ∨ (t = 2 ∧ bt = false) := by
      intro i j k t bt hle
      -- For any `b0, b1 : Bool`, if `emb.phi (ptOf j t bt) ≤ emb.phi (ptOf i 0 b0) ⊔ emb.phi (ptOf i 1 b1)`,
      -- then either `ptOf j t bt = ptOf i 0 b0`, or `ptOf j t bt = ptOf i 1 b1`, or they are 3 distinct collinear points -> zero sum!
      have hgen : ∀ (b0 b1 : Bool),
          (emb.phi (ptOf j t bt)).1 ≤ (emb.phi (ptOf i 0 b0)).1 ⊔ (emb.phi (ptOf i 1 b1)).1 →
          j = i ∧ ((t = 0 ∧ bt = b0) ∨ (t = 1 ∧ bt = b1) ∨
            (t = 2 ∧ (if b0 then T else 0) + (if b1 then T else 0) + (if bt then T else 0) = 0)) := by
        intro b0 b1 hsub
        by_cases heq0 : ptOf j t bt = ptOf i 0 b0
        · rcases hpt_inj j i t 0 bt b0 heq0 with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases heq1 : ptOf j t bt = ptOf i 1 b1
          · rcases hpt_inj j i t 1 bt b1 heq1 with ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · -- Three distinct points on the line `emb.phi (ptOf i 0 b0) ⊔ emb.phi (ptOf i 1 b1)`!
            let ℓ : PGHyperplane 2 F := ⟨(emb.phi (ptOf i 0 b0)).1 ⊔ (emb.phi (ptOf i 1 b1)).1,
              hline_dim _ _ (hpt_ne i 0 1 b0 b1 (by decide))⟩
            have hcol : AreCollinear (emb.phi (ptOf i 0 b0)) (emb.phi (ptOf i 1 b1)) (emb.phi (ptOf j t bt)) :=
              ⟨ℓ, le_sup_left, le_sup_right, hsub⟩
            have hsum0 : ptOf i 0 b0 + ptOf i 1 b1 + ptOf j t bt = 0 :=
              (emb.collinear_iff _ _ _
                (fun h => (by decide : (0 : Fin 3) ≠ 1) (hpt_inj i i 0 1 b0 b1 h).2.1)
                (Ne.symm heq0) (Ne.symm heq1)).mp hcol
            have ⟨ht_ne, _, hij, hTsum⟩ := hzero_sum i i j 0 1 t b0 b1 bt hsum0
            have ht2 : t = 2 := by fin_cases t <;> first | exact absurd rfl ht_ne.2.1 | exact absurd rfl ht_ne.2.2 | rfl
            exact ⟨hij.symm, Or.inr (Or.inr ⟨ht2, hTsum⟩)⟩
      fin_cases k
      · rcases hgen false false hle with ⟨rfl, h | h | ⟨rfl, hT⟩⟩
        · exact ⟨rfl, Or.inl h⟩
        · exact ⟨rfl, Or.inr (Or.inl h)⟩
        · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          cases bt
          · rfl
          · simp at hT; exact absurd hT hT_ne0
      · rcases hgen false true hle with ⟨rfl, h | h | ⟨rfl, hT⟩⟩
        · exact ⟨rfl, Or.inl h⟩
        · exact ⟨rfl, Or.inr (Or.inl h)⟩
        · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          cases bt
          · simp at hT; exact absurd hT hT_ne0
          · rfl
      · rcases hgen true false hle with ⟨rfl, h | h | ⟨rfl, hT⟩⟩
        · exact ⟨rfl, Or.inl h⟩
        · exact ⟨rfl, Or.inr (Or.inl h)⟩
        · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          cases bt
          · simp at hT; exact absurd hT hT_ne0
          · rfl
      · rcases hgen true true hle with ⟨rfl, h | h | ⟨rfl, hT⟩⟩
        · exact ⟨rfl, Or.inl h⟩
        · exact ⟨rfl, Or.inr (Or.inl h)⟩
        · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          cases bt
          · rfl
          · simp [hT_add] at hT; exact absurd hT hT_ne0
    -- Distinct lines `lineOf i a ≠ lineOf i b` for `a ≠ b`:
    have hline_ne : ∀ (i : Fin g) (a b : Fin 4), a ≠ b → (lineOf i a).1 ≠ (lineOf i b).1 := by
      intro i a b hab heq
      have hsub : ∀ p : PGPoint 2 F, p.1 ≤ (lineOf i a).1 → p.1 ≤ (lineOf i b).1 :=
        fun p hp => heq ▸ hp
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · have h := (hon_line_iff i i 1 1 false (hsub _ le_sup_right)).2; simp at h
      · have h := (hon_line_iff i i 2 0 false (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 3 0 false (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 0 1 true (hsub _ le_sup_right)).2; simp at h
      · exact absurd rfl hab
      · have h := (hon_line_iff i i 2 0 false (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 3 0 false (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 0 0 true (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 1 0 true (hsub _ le_sup_left)).2; simp at h
      · exact absurd rfl hab
      · have h := (hon_line_iff i i 3 1 false (hsub _ le_sup_right)).2; simp at h
      · have h := (hon_line_iff i i 0 0 true (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 1 0 true (hsub _ le_sup_left)).2; simp at h
      · have h := (hon_line_iff i i 2 1 true (hsub _ le_sup_right)).2; simp at h
      · exact absurd rfl hab
    -- Every pairwise intersection `(lineOf i a).1 ⊓ (lineOf i b).1` is one of the 6 points `emb.phi (ptOf i t bt)`!
    have hinter_pt : ∀ (i : Fin g) (a b : Fin 4), a ≠ b →
        ∃ (t : Fin 3) (bt : Bool), (lineOf i a).1 ⊓ (lineOf i b).1 = (emb.phi (ptOf i t bt)).1 := by
      intro i a b hab
      have h02 : (emb.phi (ptOf i 2 false)).1 ≤ (lineOf i 0).1 := hthird_on i false false false (by simp)
      have h12 : (emb.phi (ptOf i 2 true)).1 ≤ (lineOf i 1).1 := hthird_on i false true true (by simp [hT_add])
      have h22 : (emb.phi (ptOf i 2 true)).1 ≤ (lineOf i 2).1 := hthird_on i true false true (by simp [hT_add])
      have h32 : (emb.phi (ptOf i 2 false)).1 ≤ (lineOf i 3).1 := hthird_on i true true false (by simp [hT_add])
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨0, false, hinter_eq i 0 1 hab 0 false le_sup_left le_sup_left (hline_ne i 0 1 hab)⟩
      · exact ⟨1, false, hinter_eq i 0 2 hab 1 false le_sup_right le_sup_right (hline_ne i 0 2 hab)⟩
      · exact ⟨2, false, hinter_eq i 0 3 hab 2 false h02 h32 (hline_ne i 0 3 hab)⟩
      · exact ⟨0, false, hinter_eq i 1 0 hab 0 false le_sup_left le_sup_left (hline_ne i 1 0 hab)⟩
      · exact absurd rfl hab
      · exact ⟨2, true, hinter_eq i 1 2 hab 2 true h12 h22 (hline_ne i 1 2 hab)⟩
      · exact ⟨1, true, hinter_eq i 1 3 hab 1 true le_sup_right le_sup_right (hline_ne i 1 3 hab)⟩
      · exact ⟨1, false, hinter_eq i 2 0 hab 1 false le_sup_right le_sup_right (hline_ne i 2 0 hab)⟩
      · exact ⟨2, true, hinter_eq i 2 1 hab 2 true h22 h12 (hline_ne i 2 1 hab)⟩
      · exact absurd rfl hab
      · exact ⟨0, true, hinter_eq i 2 3 hab 0 true le_sup_left le_sup_left (hline_ne i 2 3 hab)⟩
      · exact ⟨2, false, hinter_eq i 3 0 hab 2 false h32 h02 (hline_ne i 3 0 hab)⟩
      · exact ⟨1, true, hinter_eq i 3 1 hab 1 true le_sup_right le_sup_right (hline_ne i 3 1 hab)⟩
      · exact ⟨0, true, hinter_eq i 3 2 hab 0 true le_sup_left le_sup_left (hline_ne i 3 2 hab)⟩
      · exact absurd rfl hab
    -- No 3 lines of `lineOf i` are concurrent!
    have hno3 : ∀ (i : Fin g) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        (lineOf i a).1 ⊓ (lineOf i b).1 ⊓ (lineOf i c).1 = ⊥ := by
      intro i a b c hab hac hbc
      rcases hinter_pt i a b hab with ⟨t, bt, hpt⟩
      rw [hpt]
      -- If `emb.phi (ptOf i t bt) ⊓ lineOf i c ≠ ⊥`, then `emb.phi (ptOf i t bt) ≤ lineOf i c`,
      -- so `(t, bt)` lies on all 3 lines `a, b, c`, impossible!
      by_contra hne_bot
      have hle_c : (emb.phi (ptOf i t bt)).1 ≤ (lineOf i c).1 := by
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨w, hw, hw0⟩
        have heq1 : Submodule.span F {w} = (emb.phi (ptOf i t bt)).1 :=
          Submodule.eq_of_le_of_finrank_eq (by rw [Submodule.span_singleton_le_iff_mem]; exact hw.1)
            (by rw [finrank_span_singleton hw0, (emb.phi _).2])
        rw [← heq1, Submodule.span_singleton_le_iff_mem]; exact hw.2
      have hle_a : (emb.phi (ptOf i t bt)).1 ≤ (lineOf i a).1 := by rw [← hpt]; exact inf_le_left
      have hle_b : (emb.phi (ptOf i t bt)).1 ≤ (lineOf i b).1 := by rw [← hpt]; exact inf_le_right
      have ha' := (hon_line_iff i i a t bt hle_a).2
      have hb' := (hon_line_iff i i b t bt hle_b).2
      have hc' := (hon_line_iff i i c t bt hle_c).2
      exact hdec_z2_quad_no3 a b c t bt hab hac hbc ha' hb' hc'
    let Q : Fin g → CompleteQuad F := fun i => ⟨lineOf i, hno3 i⟩
    refine ⟨Q, ?_, ?_⟩
    · -- `no_cross_inc`
      intro i j hij a b c hbc hle
      rcases hinter_pt j b c hbc with ⟨t, bt, hpt⟩
      change (lineOf j b).1 ⊓ (lineOf j c).1 ≤ (lineOf i a).1 at hle
      rw [hpt] at hle
      exact hij ((hon_line_iff i j a t bt hle).1).symm
    · -- `no_3_group_col`
      intro i j k hij hik hjk a1 b1 h1 a2 b2 h2 a3 b3 h3 ℓ ⟨hl1, hl2, hl3⟩
      rcases hinter_pt i a1 b1 h1 with ⟨t1, bt1, hp1⟩
      rcases hinter_pt j a2 b2 h2 with ⟨t2, bt2, hp2⟩
      rcases hinter_pt k a3 b3 h3 with ⟨t3, bt3, hp3⟩
      change (lineOf i a1).1 ⊓ (lineOf i b1).1 ≤ ℓ.1 at hl1
      change (lineOf j a2).1 ⊓ (lineOf j b2).1 ≤ ℓ.1 at hl2
      change (lineOf k a3).1 ⊓ (lineOf k b3).1 ≤ ℓ.1 at hl3
      rw [hp1] at hl1; rw [hp2] at hl2; rw [hp3] at hl3
      have hcol : AreCollinear (emb.phi (ptOf i t1 bt1)) (emb.phi (ptOf j t2 bt2)) (emb.phi (ptOf k t3 bt3)) :=
        ⟨ℓ, hl1, hl2, hl3⟩
      have hsum0 : ptOf i t1 bt1 + ptOf j t2 bt2 + ptOf k t3 bt3 = 0 :=
        (emb.collinear_iff _ _ _
          (fun h => hij (hpt_inj i j t1 t2 bt1 bt2 h).1)
          (fun h => hik (hpt_inj i k t1 t3 bt1 bt3 h).1)
          (fun h => hjk (hpt_inj j k t2 t3 bt2 bt3 h).1)).mp hcol
      exact hij (hzero_sum i j k t1 t2 t3 bt1 bt2 bt3 hsum0).2.1

/-- Explicit `CITED` hypothesis structure for Behrend (1946):
there exists `c₀ > 0` such that for all `N ≥ 1`, there is a `3`-AP-free `S ⊆ {1, ..., N}`
with `|S| ≥ N * exp(-c₀ * √(log N))`. -/
structure Behrend46_3APFree : Prop where
  exists_const : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ S : Finset ℕ, Is3APFree N S ∧
      (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) ≤ (S.card : ℝ)

/-- **Theorem 4** (Full near-linear upper bound for `r = 4, a = 1, h = 3`):
Given `CITED` Behrend (1946) and Waterhouse (1969) Thm. 4.1, there exists `C > 0` such that
for every finite field `F` of size `q ≥ 401` and every `1 ≤ g ≤ q * exp(-C * √(log q))`,
there exists a `(4g, 4, 3, 1)` MR-LRC over `F`. -/
theorem thm4_near_linear_r4 (hBehrend : Behrend46_3APFree) (hWaterhouse : Waterhouse69_EvenQ_CyclicCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 401 ≤ q → IsPrimePow q →
      ∀ (g : ℕ), 1 ≤ g → (g : ℝ) ≤ (q : ℝ) * Real.exp (-C * Real.sqrt (Real.log (q : ℝ))) →
      ExistsMRLRC q g 4 3 1 := by
  rcases hBehrend.exists_const with ⟨c₀, hc₀_pos, hB⟩
  -- Choose `C = c₀ + Real.log 800` (since for `q ≥ 401`, `√(log q) ≥ √(log 401) ≥ 1`, so `exp(-C √(log q)) ≤ (1/800) exp(-c₀ √(log N))`!)
  let C : ℝ := c₀ + Real.log 800
  have hlog800_pos : 0 < Real.log 800 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := add_pos hc₀_pos hlog800_pos
  refine ⟨C, hC_pos, fun q hq401 hpp g hg1 hg_le => ?_⟩
  -- Obtain a finite field `F` of order `q` via `FiniteField.exists_field_of_isPrimePow` or `GaloisField`!
  -- Actually `IsPrimePow q` gives `q = p^k`, so `GaloisField p k` has card `q`!
  rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp_prime⟩
  let F := GaloisField p k
  letI : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk_pos.ne'
  -- Split into `q` odd (`M = (q - 1) / 2 ≥ 200`) vs `q` even (`M = q / 2 ≥ 200`)
  have hM_emb : ∃ M : ℕ, 200 ≤ M ∧ 2 * M + 1 ≥ p ^ k ∧ M ≤ p ^ k ∧ Nonempty (CyclicCurveEmbedding F M) := by
    by_cases heven : Even (p ^ k)
    · rcases heven with ⟨M, hM⟩
      have h2M : p ^ k = 2 * M := by omega
      have hM200 : 200 ≤ M := by omega
      have hne := hWaterhouse.exists_embedding F M (by omega) (hFcard.trans h2M) (by rw [hFcard, h2M]; exact even_two_mul M)
      exact ⟨M, hM200, by omega, by omega, hne⟩
    · have hodd : Odd (p ^ k) := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨M, hM⟩
      have hM200 : 200 ≤ M := by omega
      exact ⟨M, hM200, by omega, by omega, thm4_odd_q_embedding (by omega) (hFcard.trans hM)⟩
  rcases hM_emb with ⟨M, hM200, h2M_ge, hM_le, ⟨emb⟩⟩
  let N := M / 200
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  rcases hB N hN1 with ⟨S, hS, hS_card⟩
  -- Show `g ≤ S.card`:
  -- First, `N ≥ M / 200` and `2M + 1 ≥ q ≥ 401` implies `800 * N ≥ q`!
  have h800N : p ^ k ≤ 800 * N := by
    have h1 : 200 * N + 199 ≥ M := by
      have := Nat.div_add_mod M 200
      have := Nat.mod_lt M (by norm_num : 0 < 200)
      omega
    omega
  have hq_div_800 : ((p ^ k : ℕ) : ℝ) / 800 ≤ (N : ℝ) := by
    have : ((p ^ k : ℕ) : ℝ) ≤ 800 * (N : ℝ) := by exact_mod_cast h800N
    linarith
  have hlog_ge1 : 1 ≤ Real.sqrt (Real.log ((p ^ k : ℕ) : ℝ)) := by
    have hq_ge_e : Real.exp 1 ≤ ((p ^ k : ℕ) : ℝ) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hq3 : (3 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ p ^ k by omega)
      linarith
    have hlog1 : 1 ≤ Real.log ((p ^ k : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hq_ge_e
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlog1
  have hlogN_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log ((p ^ k : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log (Nat.cast_pos.mpr hN1)
    exact_mod_cast (show N ≤ p ^ k by dsimp [N]; omega)
  have hg_le_S : g ≤ S.card := by
    have hreal : (g : ℝ) ≤ (S.card : ℝ) := by
      calc (g : ℝ)
          ≤ ((p ^ k : ℕ) : ℝ) * Real.exp (-C * Real.sqrt (Real.log ((p ^ k : ℕ) : ℝ))) := hg_le
        _ = ((p ^ k : ℕ) : ℝ) * Real.exp (-(Real.log 800) * Real.sqrt (Real.log ((p ^ k : ℕ) : ℝ))) *
              Real.exp (-c₀ * Real.sqrt (Real.log ((p ^ k : ℕ) : ℝ))) := by
            dsimp [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ((p ^ k : ℕ) : ℝ) * Real.exp (-(Real.log 800)) *
              Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              apply Real.exp_le_exp.mpr
              nlinarith
            · apply Real.exp_le_exp.mpr
              nlinarith
            · positivity
            · positivity
        _ = (((p ^ k : ℕ) : ℝ) / 800) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 800), div_eq_mul_inv]
        _ ≤ (N : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hq_div_800 (Real.exp_pos _).le
        _ ≤ (S.card : ℝ) := hS_card
    exact_mod_cast hreal
  rcases thm4_z2_lift_construction hM200 emb hS hg1 hg_le_S with ⟨L, G, hMR⟩
  exact ⟨F, inferInstance, inferInstance, hFcard, L, G, hMR⟩

/-- **Theorem 4 `qStar` consequence (Eq. (18))**:
Given `CITED` Behrend (1946) and Waterhouse (1969) Thm. 4.1, there exists an absolute constant
`C > 0` such that for all `g ≥ 2`, `q*(4g, 4, 3, 1) ≤ g * exp(C * √(log g))`. -/
theorem thm4_near_linear_r4_qStar (hBehrend : Behrend46_3APFree)
    (hWaterhouse : Waterhouse69_EvenQ_CyclicCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ), 2 ≤ g →
      (qStar g 4 3 1 : ℝ) ≤ (g : ℝ) * Real.exp (C * Real.sqrt (Real.log (g : ℝ))) := by
  rcases thm4_near_linear_r4 hBehrend hWaterhouse with ⟨C₁, hC₁_pos, hthm4⟩
  let A : ℝ := max (4 * C₁ ^ 2 + 4) 20
  have hA20 : 20 ≤ A := le_max_right _ _
  have hA_C1 : 4 * C₁ ^ 2 + 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  refine ⟨A + 2, by linarith, fun g hg2 => ?_⟩
  -- `log 2 > 1/2`, hence `log g ≥ log 2 > 1/2` and `√(log g) > 1/2`
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h1]
        have := Real.exp_one_lt_d9
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half
    rwa [Real.log_exp] at hlog
  have hlog2_le_logg : Real.log 2 ≤ Real.log (g : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hg2)
  have hlogg_gt_half : (1 / 2 : ℝ) < Real.log (g : ℝ) := lt_of_lt_of_le hlog2_gt_half hlog2_le_logg
  have hsqrt_gt_half : (1 / 2 : ℝ) < Real.sqrt (Real.log (g : ℝ)) := by
    have h1 : (1 / 4 : ℝ) < Real.log (g : ℝ) := by linarith
    have h2 : Real.sqrt (1 / 4 : ℝ) < Real.sqrt (Real.log (g : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) h1
    have h3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hlog := Real.log_lt_log (by norm_num) h2_lt_e
    rwa [Real.log_exp] at hlog
  -- Set `t = g * exp(A * √(log g))` and pick the least `k` with `t ≤ 2^k`
  let t : ℝ := (g : ℝ) * Real.exp (A * Real.sqrt (Real.log (g : ℝ)))
  have ht_ge_512 : (512 : ℝ) ≤ t := by
    have h10 : (10 : ℝ) ≤ A * Real.sqrt (Real.log (g : ℝ)) := by nlinarith
    have hexp10 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_ge : Real.exp 10 ≤ Real.exp (A * Real.sqrt (Real.log (g : ℝ))) :=
      Real.exp_le_exp.mpr h10
    have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    dsimp only [t]
    nlinarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hex_k : ∃ k : ℕ, t ≤ (2 : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, le_trans hn.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  let k : ℕ := Nat.find hex_k
  have hk_spec : t ≤ (2 : ℝ) ^ k := Nat.find_spec hex_k
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hk_spec
    linarith
  have hk_prev : (2 : ℝ) ^ (k - 1) < t := by
    have hlt : k - 1 < k := by omega
    exact lt_of_not_ge (Nat.find_min hex_k hlt)
  have h2k_le_2t : (2 : ℝ) ^ k ≤ 2 * t := by
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    linarith
  -- Show `q = 2^k` satisfies `401 ≤ q`, `IsPrimePow q`, and `g ≤ q * exp(-C₁ * √(log q))`
  let q : ℕ := 2 ^ k
  have hq401 : 401 ≤ q := by
    have : (401 : ℝ) ≤ (q : ℝ) := by
      push_cast [q]; linarith
    exact_mod_cast this
  have hq_pp : IsPrimePow q := (Nat.prime_two.isPrimePow).pow (by omega)
  have hlog_q_le : Real.log (q : ℝ) ≤ (2 + 2 * A) * Real.log (g : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by push_cast [q]; positivity
    have ht_pos : (0 : ℝ) < t := by linarith
    have hq_le : (q : ℝ) ≤ 2 * t := by push_cast [q]; exact h2k_le_2t
    have hlog_le : Real.log (q : ℝ) ≤ Real.log (2 * t) := Real.log_le_log hq_pos hq_le
    have hlog_2t : Real.log (2 * t) = Real.log 2 + Real.log (g : ℝ) + A * Real.sqrt (Real.log (g : ℝ)) := by
      dsimp only [t]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    rw [hlog_2t] at hlog_le
    -- `A * √(log g) ≤ 2 * A * log g` since `1/2 ≤ √(log g)`
    have hsqrt_le : Real.sqrt (Real.log (g : ℝ)) ≤ 2 * Real.log (g : ℝ) := by
      have hsq : Real.sqrt (Real.log (g : ℝ)) ^ 2 = Real.log (g : ℝ) :=
        Real.sq_sqrt (by linarith)
      nlinarith
    nlinarith
  have hC1_sqrt_le : C₁ * Real.sqrt (Real.log (q : ℝ)) ≤ A * Real.sqrt (Real.log (g : ℝ)) := by
    have hsq_le : (C₁ * Real.sqrt (Real.log (q : ℝ))) ^ 2 ≤ (A * Real.sqrt (Real.log (g : ℝ))) ^ 2 := by
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      rw [mul_pow, mul_pow, Real.sq_sqrt hlogq_nn, Real.sq_sqrt (by linarith)]
      have hC1_bound : C₁ ^ 2 * (2 + 2 * A) ≤ A ^ 2 := by nlinarith
      nlinarith
    have hnn1 : 0 ≤ C₁ * Real.sqrt (Real.log (q : ℝ)) := by positivity
    have hnn2 : 0 ≤ A * Real.sqrt (Real.log (g : ℝ)) := by positivity
    nlinarith
  have hg_le_q : (g : ℝ) ≤ (q : ℝ) * Real.exp (-C₁ * Real.sqrt (Real.log (q : ℝ))) := by
    have h1 : (g : ℝ) * Real.exp (C₁ * Real.sqrt (Real.log (q : ℝ))) ≤ (q : ℝ) := by
      calc (g : ℝ) * Real.exp (C₁ * Real.sqrt (Real.log (q : ℝ)))
          ≤ (g : ℝ) * Real.exp (A * Real.sqrt (Real.log (g : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hC1_sqrt_le) (Nat.cast_nonneg g)
        _ = t := rfl
        _ ≤ (q : ℝ) := by push_cast [q]; exact hk_spec
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  have hex_mr : ExistsMRLRC q g 4 3 1 := hthm4 q hq401 hq_pp g (by omega) hg_le_q
  have hqstar_le : (qStar g 4 3 1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast qStar_le_of_exists hex_mr
  -- Finally `q ≤ 2 * t ≤ g * exp((A + 2) * √(log g))`
  calc (qStar g 4 3 1 : ℝ)
      ≤ (q : ℝ) := hqstar_le
    _ ≤ 2 * t := by push_cast [q]; exact h2k_le_2t
    _ = (g : ℝ) * (Real.exp (Real.log 2) * Real.exp (A * Real.sqrt (Real.log (g : ℝ)))) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; dsimp only [t]; ring
    _ = (g : ℝ) * Real.exp (Real.log 2 + A * Real.sqrt (Real.log (g : ℝ))) := by
        rw [← Real.exp_add]
    _ ≤ (g : ℝ) * Real.exp ((A + 2) * Real.sqrt (Real.log (g : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g)
        apply Real.exp_le_exp.mpr
        nlinarith

end Z2LiftConstruction

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
