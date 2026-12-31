import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Signed
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Sphere
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Ops
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Nat.Log

/-!
# Signed rates for `Q_m` over every field and for `E₀₁ ⊗ K₃` via matrix multiplication
(Theorem 5 and Proposition 7)

1. **Theorem 5 (`thm_signed_qm`):** Over EVERY field `F` (infinite or finite) and every `m ≥ 3`,
   every rate below `1` is signed-achievable for `Q_m` on `K_{2,m}` with `r = 1`.
   - Behrend-type `(m-1)`-average-free set `G ⊆ [0, L]` via base-`B` encoding of a sphere set.
   - Infinite `F`: pick `ρ ≠ 0` avoiding the roots of `∏_{k=1}^{2K} (X^k - 1)` and apply
     `Signed.qnet_signed`.
   - Finite `F`: pass to `K = FiniteField.Extension F p f` of degree `f = O(log L)` with
     `s^f - 1 > 2K`, pick a generator `ρ ∈ Kˣ`, apply `Signed.qnet_signed`, descend via an
     `F`-basis and linear functional `λ : K →ₗ[F] F` with `λ 1 = 1` to catalyst `r = f^(m+2)`,
     and absorb the catalyst into the wire alphabet `D₀ * r` along a spanning tree of `K_{2,m}`.
2. **Proposition 7 (`prop_signed_k23`):** Over every field `F`, if `ω ≥ 2` is an upper bound on
   the matrix multiplication exponent over `F`, then every rate below `ω / (2 * (ω - 1))` is
   signed-achievable for `E₀₁ ⊗ K₃` on `K_{2,3}` with `r = 1`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.SignedRates

open InfoTheory.PaperProofs.HeraldedNetworkCoding
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Signed
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Sphere
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Ops

/-! ### Step 1: Behrend-type `(m - 1)`-average-free set `G ⊆ {0, ..., L}` -/

section AverageFreeSet

/-- Base-`B` encoding of a digit vector `a : Fin d → ℕ`. -/
def baseEnc (B : ℕ) {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  ∑ k : Fin d, a k * B ^ k.val

private lemma baseEnc_lt (B : ℕ) (hB : 0 < B) :
    ∀ {d : ℕ} (a : Fin d → ℕ), (∀ k, a k < B) → baseEnc B a < B ^ d
  | 0, _, _ => by simp [baseEnc]
  | d + 1, a, ha => by
    unfold baseEnc
    rw [Fin.sum_univ_castSucc]
    have hih := baseEnc_lt B hB (fun k : Fin d => a k.castSucc) (fun k => ha k.castSucc)
    have hlast : a (Fin.last d) ≤ B - 1 := Nat.le_sub_one_of_lt (ha (Fin.last d))
    have hmul : a (Fin.last d) * B ^ d ≤ (B - 1) * B ^ d := Nat.mul_le_mul_right _ hlast
    have hpow : (B - 1) * B ^ d + B ^ d = B ^ (d + 1) := by
      have : (B - 1) + 1 = B := Nat.sub_add_cancel hB
      calc (B - 1) * B ^ d + B ^ d = ((B - 1) + 1) * B ^ d := by ring
        _ = B * B ^ d := by rw [this]
        _ = B ^ (d + 1) := (pow_succ' B d).symm
    have hcast : (∑ x : Fin d, a x.castSucc * B ^ x.val) = baseEnc B (fun k : Fin d => a k.castSucc) := rfl
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma baseEnc_inj (B : ℕ) (hB : 0 < B) :
    ∀ {d : ℕ} (a b : Fin d → ℕ), (∀ k, a k < B) → (∀ k, b k < B) →
      baseEnc B a = baseEnc B b → a = b
  | 0, a, b, _, _, _ => funext fun k => Fin.elim0 k
  | d + 1, a, b, ha, hb, heq => by
    unfold baseEnc at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hlt_a := baseEnc_lt B hB (fun k : Fin d => a k.castSucc) (fun k => ha k.castSucc)
    have hlt_b := baseEnc_lt B hB (fun k : Fin d => b k.castSucc) (fun k => hb k.castSucc)
    have hBpos : 0 < B ^ d := pow_pos hB d
    have hlast : a (Fin.last d) = b (Fin.last d) := by
      have h1 := congrArg (· / B ^ d) heq
      unfold baseEnc at hlt_a hlt_b
      rw [Nat.add_mul_div_right _ _ hBpos, Nat.add_mul_div_right _ _ hBpos,
        Nat.div_eq_of_lt hlt_a, Nat.div_eq_of_lt hlt_b, zero_add, zero_add] at h1
      exact h1
    have hrest : baseEnc B (fun k : Fin d => a k.castSucc) = baseEnc B (fun k : Fin d => b k.castSucc) := by
      rw [hlast] at heq
      exact Nat.add_right_cancel heq
    have hprev := baseEnc_inj B hB _ _ (fun k => ha k.castSucc) (fun k => hb k.castSucc) hrest
    funext k
    refine Fin.lastCases hlast (fun k' => congrFun hprev k') k

/-- Construction of a Behrend-type `(m - 1)`-average-free set `G ⊆ [0, B^d]` with
`G.card * (1 + d * N₀^2) ≥ (N₀ + 1)^d`, where `B = (m - 1) * N₀ + 1`. -/
theorem exists_signed_set (m N₀ d : ℕ) (hm : 3 ≤ m) (hN₀ : 1 ≤ N₀) :
    let B := (m - 1) * N₀ + 1
    ∃ G : Finset ℕ,
      (N₀ + 1) ^ d ≤ G.card * (1 + d * N₀ ^ 2) ∧
      (∀ x ∈ G, x ≤ B ^ d) ∧
      (∀ u₀ ∈ G, ∀ u : Fin (m - 1) → ℕ, (∀ j, u j ∈ G) →
        (∑ j : Fin (m - 1), u j) = (m - 1) * u₀ → ∀ j, u j = u₀) := by
  intro B
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨q, sv, R2, hq, hinj, hb, hnorm⟩ := exists_sphere d (N₀ + 1) (by omega)
  let enc : Fin q → ℕ := fun i => baseEnc B (fun k => (sv i k).toNat)
  have hdig : ∀ i k, (sv i k).toNat < B := fun i k => by
    have h1 := hb i k
    have hle : (sv i k).toNat ≤ N₀ := by omega
    have hmul : N₀ ≤ (m - 1) * N₀ := Nat.le_mul_of_pos_left N₀ (by omega)
    dsimp [B]; omega
  have henc_inj : Function.Injective enc := fun i₁ i₂ h => by
    have h1 := baseEnc_inj B hB _ _ (hdig i₁) (hdig i₂) h
    apply hinj; funext k
    have hk := congrFun h1 k
    have ha := (hb i₁ k).1; have hb' := (hb i₂ k).1
    omega
  refine ⟨univ.image enc, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ henc_inj, card_univ, Fintype.card_fin]
    simpa using hq
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact (baseEnc_lt B hB _ (hdig i)).le
  · intro u₀ hu₀ u hu hsum j
    obtain ⟨i₀, _, rfl⟩ := mem_image.1 hu₀
    have hex : ∀ r : Fin (m - 1), ∃ ir : Fin q, enc ir = u r := fun r => by
      obtain ⟨ir, _, hir⟩ := mem_image.1 (hu r)
      exact ⟨ir, hir⟩
    choose idx hidx using hex
    have hsum' : ∑ r : Fin (m - 1), enc (idx r) = (m - 1) * enc i₀ := by
      simpa [hidx] using hsum
    -- Rewrite both sides as baseEnc B of digit sums
    have hLHS : ∑ r : Fin (m - 1), enc (idx r) =
        baseEnc B (fun k => ∑ r : Fin (m - 1), (sv (idx r) k).toNat) := by
      unfold enc baseEnc
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
    have hRHS : (m - 1) * enc i₀ =
        baseEnc B (fun k => (m - 1) * (sv i₀ k).toNat) := by
      unfold enc baseEnc
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hLHS, hRHS] at hsum'
    have hdigL : ∀ k : Fin d, ∑ r : Fin (m - 1), (sv (idx r) k).toNat < B := fun k => by
      have h1 : ∑ r : Fin (m - 1), (sv (idx r) k).toNat ≤ ∑ _r : Fin (m - 1), N₀ :=
        Finset.sum_le_sum fun r _ => by have := hb (idx r) k; omega
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      dsimp [B]; omega
    have hdigR : ∀ k : Fin d, (m - 1) * (sv i₀ k).toNat < B := fun k => by
      have h1 : (sv i₀ k).toNat ≤ N₀ := by have := hb i₀ k; omega
      have h2 := Nat.mul_le_mul_left (m - 1) h1
      dsimp [B]; omega
    have hEq := baseEnc_inj B hB _ _ hdigL hdigR hsum'
    -- Apply sphere_forcing with c ≡ 1 on Fin (m - 1)
    have hbal : ∀ k : Fin d, ∑ r : Fin (m - 1), (1 : ℤ) * sv (idx r) k =
        (∑ _r : Fin (m - 1), (1 : ℤ)) * sv i₀ k := fun k => by
      have hk := congrFun hEq k
      simp only [one_mul, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hnat : (∑ r : Fin (m - 1), ((sv (idx r) k).toNat : ℤ)) =
          ((m - 1 : ℕ) : ℤ) * ((sv i₀ k).toNat : ℤ) := by exact_mod_cast hk
      have hcongr : ∀ r : Fin (m - 1), ((sv (idx r) k).toNat : ℤ) = sv (idx r) k := fun r =>
        Int.toNat_of_nonneg (hb (idx r) k).1
      simp_rw [hcongr] at hnat
      rw [Int.toNat_of_nonneg (hb i₀ k).1] at hnat
      exact hnat
    have hforce : ∀ r : Fin (m - 1), sv (idx r) = sv i₀ := by
      have hsum_sq : ∑ r : Fin (m - 1), ∑ k : Fin d, (sv (idx r) k - sv i₀ k) ^ 2 = 0 := by
        have hexp : ∀ r : Fin (m - 1), ∑ k : Fin d, (sv (idx r) k - sv i₀ k) ^ 2 =
            2 * R2 - 2 * ∑ k : Fin d, sv (idx r) k * sv i₀ k := fun r => by
          have h1 : ∀ k : Fin d, (sv (idx r) k - sv i₀ k) ^ 2 =
              sv (idx r) k ^ 2 + sv i₀ k ^ 2 - 2 * (sv (idx r) k * sv i₀ k) := fun k => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hr := hnorm (idx r)
          have h0 := hnorm i₀
          linarith
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∑ k : Fin d, ∑ r : Fin (m - 1), sv (idx r) k * sv i₀ k =
            ((m - 1 : ℕ) : ℤ) * R2 := by
          have h1 : ∀ k : Fin d, ∑ r : Fin (m - 1), sv (idx r) k * sv i₀ k =
              ((m - 1 : ℕ) : ℤ) * sv i₀ k ^ 2 := fun k => by
            rw [← Finset.sum_mul]
            have hb' := hbal k
            simp only [one_mul, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb'
            rw [hb']; ring
          simp_rw [h1, ← Finset.mul_sum]
          rw [hnorm i₀]
        rw [hinner]; ring
      intro r
      have hr0 : ∑ k : Fin d, (sv (idx r) k - sv i₀ k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => Finset.sum_nonneg fun k _ => sq_nonneg _).1 hsum_sq r (mem_univ r)
      funext k
      have hk0 : (sv (idx r) k - sv i₀ k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).1 hr0 k (mem_univ k)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hk0)
    have hij : idx j = i₀ := hinj (hforce j)
    rw [← hidx j, hij]

end AverageFreeSet

/-! ### Step 2: Infinite-field existence of `ρ` and finite-field descent + spanning-tree catalyst absorption -/

section FieldLift

/-- In any infinite field `F`, for every `K : ℕ` there exists `ρ ≠ 0` with `ρ^k ≠ 1`
for all `1 ≤ k ≤ 2 * K`. -/
theorem exists_good_rho_infinite (F : Type*) [Field F] [Infinite F] (K : ℕ) :
    ∃ ρ : F, ρ ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2 * K → ρ ^ k ≠ 1 := by
  classical
  -- Avoid the finite set of roots of X^k - 1 (1 ≤ k ≤ 2K) together with {0}
  let bad : Finset F :=
    insert (0 : F) ((Finset.Icc 1 (2 * K)).biUnion fun k => (Polynomial.X ^ k - 1 : Polynomial F).roots.toFinset)
  obtain ⟨ρ, hρ⟩ := Infinite.exists_notMem_finset bad
  refine ⟨ρ, fun h0 => hρ (h0 ▸ mem_insert_self 0 _), fun k hk1 hk2 hpow => ?_⟩
  apply hρ
  refine mem_insert_of_mem (mem_biUnion.2 ⟨k, mem_Icc.2 ⟨hk1, hk2⟩, ?_⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots]
  · simp [hpow]
  · intro hzero
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff k) hzero
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_one,
      show k ≠ 0 by omega, Polynomial.coeff_zero, sub_zero] at hcoeff
    exact one_ne_zero hcoeff

/-- Basis descent: a signed restriction over a finite-dimensional field extension `K / F`
of degree `f = Module.finrank F K` descends to a signed restriction over `F` with catalyst
alphabet `r' = r * f ^ N.nv`. -/
theorem signed_descend {N : Net} (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] {q D r : ℕ} (H : N.Signed K q D r) :
    Nonempty (N.Signed F q D (r * (Module.finrank F K) ^ N.nv)) := by
  classical
  let f := Module.finrank F K
  have hf_pos : 0 < f := Module.finrank_pos
  -- Choose an F-basis b : Basis (Fin f) F K
  let b : Module.Basis (Fin f) F K := Module.finBasis F K
  -- Choose an F-linear functional lam : K →ₗ[F] F with lam 1 = 1
  have hinj : Function.Injective (Algebra.linearMap F K) := (algebraMap F K).injective
  obtain ⟨lam, hlam⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have hlam1 : lam 1 = 1 := by
    have := LinearMap.congr_fun hlam (1 : F)
    simpa using this
  -- Equiv between Fin (r * f ^ N.nv) and Fin r × (Fin N.nv → Fin f)
  let eCat : Fin (r * f ^ N.nv) ≃ Fin r × (Fin N.nv → Fin f) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (finFunctionFinEquiv (m := f) (n := N.nv)).symm)
  -- Local maps over F: for v = 0, multiply by lam (∏ u, b (α u))
  by_cases hnv0 : N.nv = 0
  · -- Degenerate N.nv = 0: empty product is 1 over any field
    refine ⟨{
      M := fun v _ _ _ => isEmptyElim (⟨v.val, by omega⟩ : Fin 0)
      eq := fun x => by
        have hK := H.eq x
        haveI : IsEmpty (Fin N.nv) := ⟨fun v => absurd v.isLt (by omega)⟩
        have hprodK : ∀ (t : Fin N.b → Fin D) (s : Fin r), (∏ v : Fin N.nv, H.M v (x v) (N.localIn t v) s) = 1 :=
          fun _ _ => Finset.prod_eq_one fun v _ => isEmptyElim v
        simp_rw [hprodK] at hK
        have hlamEq := congrArg lam hK
        have hR : lam (∑ _t : Fin N.b → Fin D, ∑ _s : Fin r, (1 : K)) =
            ∑ _t : Fin N.b → Fin D, ∑ _s : Fin (r * f ^ N.nv), (1 : F) := by
          trans (∑ _t : Fin N.b → Fin D, ∑ _s : Fin r, (1 : F))
          · rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [map_sum]; simp [hlam1]
          · refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin, hnv0, pow_zero, mul_one]
        rw [hR] at hlamEq
        have hRHS : (∑ _t : Fin N.b → Fin D, ∑ _s : Fin (r * f ^ N.nv), (1 : F)) =
            ∑ t : Fin N.b → Fin D, ∑ s : Fin (r * f ^ N.nv),
              ∏ v : Fin N.nv, (isEmptyElim (⟨v.val, by omega⟩ : Fin 0) : F) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            (Finset.prod_eq_one fun v _ => isEmptyElim v).symm
        rw [hRHS] at hlamEq
        split_ifs at hlamEq ⊢
        · rw [hlam1] at hlamEq; exact hlamEq
        · rw [map_zero] at hlamEq; exact hlamEq }⟩
  · have hnv_pos : 0 < N.nv := Nat.pos_of_ne_zero hnv0
    refine ⟨{
      M := fun v x τ cat =>
        let s := (eCat cat).1
        let α := (eCat cat).2
        if v.val = 0 then
          lam (∏ u : Fin N.nv, b (α u)) * (b.repr (H.M v x τ s) (α v))
        else
          b.repr (H.M v x τ s) (α v)
      eq := fun x => by
        have hK := H.eq x
        -- Expand each H.M v (x v) (localIn t v) s = ∑ a : Fin f, (b.repr ...) • b a
        have hexp : ∀ t s,
            (∏ v : Fin N.nv, H.M v (x v) (N.localIn t v) s) =
            ∑ α : Fin N.nv → Fin f, (∏ v : Fin N.nv, b.repr (H.M v (x v) (N.localIn t v) s) (α v)) •
              (∏ v : Fin N.nv, b (α v)) := fun t s => by
          have h1 : ∀ v : Fin N.nv, H.M v (x v) (N.localIn t v) s =
              ∑ a : Fin f, (b.repr (H.M v (x v) (N.localIn t v) s) a) • b a := fun v =>
            (b.sum_repr _).symm
          conv_lhs => arg 2; ext v; rw [h1 v]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp [Algebra.smul_def, Finset.prod_mul_distrib]
        have hlam_eq := congrArg lam hK
        have hLHS : lam (if N.Consistent q x then (1 : K) else 0) = if N.Consistent q x then (1 : F) else 0 := by
          split_ifs <;> simp [hlam1]
        rw [hLHS] at hlam_eq
        rw [hlam_eq]
        simp_rw [hexp, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Fintype.sum_equiv eCat.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun α _ => ?_
        simp only [eCat.apply_symm_apply]
        -- Extract factor v = 0 from the product over Fin N.nv
        let v0 : Fin N.nv := ⟨0, hnv_pos⟩
        symm
        rw [← Finset.mul_prod_erase _ _ (mem_univ v0)]
        have hv0 : (if v0.val = 0 then
            lam (∏ u : Fin N.nv, b (α u)) * b.repr (H.M v0 (x v0) (N.localIn t v0) s) (α v0)
          else b.repr (H.M v0 (x v0) (N.localIn t v0) s) (α v0)) =
            lam (∏ u : Fin N.nv, b (α u)) * b.repr (H.M v0 (x v0) (N.localIn t v0) s) (α v0) := by
          simp [v0]
        have hrest : ∏ v ∈ univ.erase v0,
            (if v.val = 0 then
              lam (∏ u : Fin N.nv, b (α u)) * b.repr (H.M v (x v) (N.localIn t v) s) (α v)
            else b.repr (H.M v (x v) (N.localIn t v) s) (α v)) =
            ∏ v ∈ univ.erase v0, b.repr (H.M v (x v) (N.localIn t v) s) (α v) :=
          Finset.prod_congr rfl fun v hv => by
            have hne : v.val ≠ 0 := fun h => (mem_erase.1 hv).1 (Fin.ext h)
            simp [hne]
        rw [hv0, hrest, mul_assoc]
        rw [Finset.mul_prod_erase univ (fun v => b.repr (H.M v (x v) (N.localIn t v) s) (α v)) (mem_univ v0), mul_comm] }⟩

/-- Spanning-tree catalyst absorption on `K_{2,m}` (`QNet m`): given a signed restriction with
wire alphabet `D₀` and catalyst `r ≥ 1`, absorb the catalyst into the wire alphabet `D₀ * r`
with `r = 1`.
Spanning tree `T_span` of `K_{2,m}`: all `m` edges from hub `0` (`e < m`) plus edge `m`
from hub `1` to middle node `0` (`e = m`). Non-tree edges (`e > m`) carry second coordinate `0`. -/
theorem qnet_absorb_catalyst {F : Type*} [Field F] {m q D₀ r : ℕ} (hm : 3 ≤ m) (hr : 0 < r)
    (H : (QNet m).Signed F q D₀ r) :
    Nonempty ((QNet m).Signed F q (D₀ * r) 1) := by
  classical
  let eW : Fin (D₀ * r) ≃ Fin D₀ × Fin r := finProdFinEquiv.symm
  let s0 : Fin r := ⟨0, hr⟩
  -- Tree predicate on edges of K_{2,m}: e.val ≤ m
  let inTree (e : Fin (2 * m)) : Prop := e.val ≤ m
  -- Every vertex v ∈ Fin (m + 2) has a distinguished incident tree edge repTree v:
  -- v = 0 => edge 0; v = 1 => edge m; v = j + 2 => edge j
  let repTree (v : Fin (m + 2)) : (QNet m).Inc v :=
    if h0 : v.val = 0 then
      ⟨⟨0, by dsimp [QNet]; omega⟩, Or.inl (Fin.ext (by simp [QNet, k2mSrc, show 0 < m by omega, h0]))⟩
    else if h1 : v.val = 1 then
      ⟨⟨m, by dsimp [QNet]; omega⟩, Or.inl (Fin.ext (by simp [QNet, k2mSrc, h1]))⟩
    else
      ⟨⟨v.val - 2, by dsimp [QNet]; have := v.isLt; omega⟩,
        Or.inr (Fin.ext (by
          simp only [QNet, k2mDst, Fin.val_mk]
          rw [Nat.mod_eq_of_lt (by have := v.isLt; omega)]
          omega))⟩
  refine ⟨{
    M := fun v x τ _ =>
      let α : Fin r := (eW (τ (repTree v))).2
      if (∀ e : (QNet m).Inc v, inTree e.1 → (eW (τ e)).2 = α) ∧
         (∀ e : (QNet m).Inc v, ¬ inTree e.1 → (eW (τ e)).2 = s0) then
        H.M v x (fun e => (eW (τ e)).1) α
      else 0
    eq := fun x => by
      rw [H.eq x]
      -- Equivalence between (Fin (2*m) → Fin (D₀ * r)) and (Fin (2*m) → Fin D₀) × (Fin (2*m) → Fin r)
      let eT : (Fin (2 * m) → Fin (D₀ * r)) ≃ (Fin (2 * m) → Fin D₀) × (Fin (2 * m) → Fin r) :=
        (Equiv.arrowCongr (Equiv.refl _) eW).trans (Equiv.arrowProdEquivProdArrow _ _ _)
      symm
      rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      simp only [Fin.sum_univ_one]
      -- For fixed t₀ : Fin (2*m) → Fin D₀, sum over c : Fin (2*m) → Fin r.
      -- Only c of the form (fun e => if inTree e then α else s0) survives!
      let cOf (α : Fin r) : Fin (2 * m) → Fin r := fun e => if inTree e then α else s0
      have hcOf_inj : Function.Injective cOf := fun α₁ α₂ h => by
        have h0 := congrFun h ⟨0, by omega⟩
        simpa [cOf, inTree] using h0
      -- Show every c not in range cOf gives product 0
      rw [← Finset.sum_subset (subset_univ (univ.image cOf))]
      · rw [Finset.sum_image (g := cOf) (by intro a _ b _ h; exact hcOf_inj h)]
        refine Finset.sum_congr rfl fun α _ => ?_
        refine Finset.prod_congr rfl fun v _ => ?_
        have hrep_in : inTree (repTree v).1 := by
          have hv : v.val < m + 2 := v.isLt
          by_cases h0 : v.val = 0
          · simp [repTree, inTree, h0]
          · by_cases h1 : v.val = 1
            · simp [repTree, inTree, h1]
            · simp [repTree, inTree, h0, h1]
        have hα : (eW ((QNet m).localIn (eT.symm (t₀, cOf α)) v (repTree v))).2 = α := by
          simp [eT, Net.localIn, cOf, hrep_in]
        have hcond : (∀ e : (QNet m).Inc v, inTree e.1 → (eW ((QNet m).localIn (eT.symm (t₀, cOf α)) v e)).2 = α) ∧
            (∀ e : (QNet m).Inc v, ¬ inTree e.1 → (eW ((QNet m).localIn (eT.symm (t₀, cOf α)) v e)).2 = s0) := by
          refine ⟨fun e he => by simp [eT, Net.localIn, cOf, he],
                  fun e he => by simp [eT, Net.localIn, cOf, he]⟩
        rw [hα, if_pos hcond]
        congr 1; funext e; simp [eT, Net.localIn]
      · intro c _ hc_not
        -- Some vertex v fails its tree/non-tree check
        by_contra hnz
        apply hc_not
        have hall : ∀ v : Fin (m + 2),
            (∀ e : (QNet m).Inc v, inTree e.1 → c e.1 = c (repTree v).1) ∧
            (∀ e : (QNet m).Inc v, ¬ inTree e.1 → c e.1 = s0) := by
          intro v
          by_contra hfail
          apply hnz
          refine Finset.prod_eq_zero (mem_univ v) ?_
          rw [if_neg]
          intro hgood; apply hfail
          simpa [eT, Net.localIn] using hgood
        -- All tree edges carry α = c 0, and all non-tree edges carry s0!
        let α := c ⟨0, by show 0 < 2 * m; omega⟩
        refine mem_image.2 ⟨α, mem_univ _, funext fun e => ?_⟩
        dsimp [cOf]
        by_cases ht : inTree e
        · rw [if_pos ht]
          have hrep0 : (repTree 0).1 = ⟨0, by show 0 < 2 * m; omega⟩ := by simp [repTree]
          have he_lt_or_eq : e.val < m ∨ e.val = m := by dsimp [inTree] at ht; omega
          rcases he_lt_or_eq with hlt | heq
          · -- e < m is incident to hub 0, so c e = c (repTree 0) = α
            have hinc0 : (QNet m).src e = 0 ∨ (QNet m).dst e = 0 := Or.inl (by simp [QNet, k2mSrc, hlt])
            have h1 := (hall 0).1 ⟨e, hinc0⟩ ht
            rw [hrep0] at h1; exact h1.symm
          · -- e = m: incident to middle node 0 (v = 2), whose repTree is edge 0!
            have he_m : e = ⟨m, by show m < 2 * m; omega⟩ := Fin.ext heq
            have hv2_inc_m : (QNet m).src e = ⟨2, by show 2 < m + 2; omega⟩ ∨ (QNet m).dst e = ⟨2, by show 2 < m + 2; omega⟩ :=
              Or.inr (Fin.ext (by simp [QNet, k2mDst, he_m]))
            have hrep2 : (repTree ⟨2, by show 2 < m + 2; omega⟩).1 = ⟨0, by show 0 < 2 * m; omega⟩ := by simp [repTree]
            have h1 := (hall ⟨2, by show 2 < m + 2; omega⟩).1 ⟨e, hv2_inc_m⟩ ht
            rw [hrep2] at h1; exact h1.symm
        · rw [if_neg ht]
          -- e > m is incident to hub 1
          have hinc1 : (QNet m).src e = 1 ∨ (QNet m).dst e = 1 :=
            Or.inl (by
              have ht' : ¬ (e.val ≤ m) := ht
              simp [QNet, k2mSrc, show ¬ (e.val < m) by omega])
          exact ((hall 1).2 ⟨e, hinc1⟩ ht).symm }⟩

/-- Finite-block signed restriction for `Q_m` over ANY field `F` (infinite or finite):
for every `m ≥ 3`, `N₀ ≥ 1`, `d ≥ 1`, there exist `q, D` with `q * (1 + d * N₀^2) ≥ (N₀ + 1)^d`,
`D = ((3m - 2) * L + 1) * r_cat` where `L = ((m - 1) * N₀ + 1)^d` and
`r_cat = 1` (if `F` is infinite) or `r_cat = (Nat.log (Fintype.card F) (2 * (m - 1) * L + 1) + 2) ^ (m + 2)`
(if `F` is finite), and `Nonempty ((QNet m).Signed F q D 1)`. -/
theorem qnet_signed_block (F : Type*) [Field F] (m N₀ d : ℕ) (hm : 3 ≤ m) (hN₀ : 1 ≤ N₀) :
    let B := (m - 1) * N₀ + 1
    let L := B ^ d
    let D₀ := (3 * m - 2) * L + 1
    ∃ (q r_cat : ℕ),
      (N₀ + 1) ^ d ≤ q * (1 + d * N₀ ^ 2) ∧
      1 ≤ r_cat ∧
      r_cat ≤ (Nat.log 2 (2 * (m - 1) * L + 1) + 2) ^ (m + 2) ∧
      Nonempty ((QNet m).Signed F q (D₀ * r_cat) 1) := by
  intro B L D₀
  obtain ⟨G, hGcard, hGle, hGfree⟩ := exists_signed_set m N₀ d hm hN₀
  have hsol : ∀ u : Fin m → ℕ, (∀ j, u j ∈ G) → (∑ j : Fin m, u j) = m * u ⟨0, by omega⟩ →
      ∀ j, u j = u ⟨0, by omega⟩ := by
    intro u hu hsum j
    let u' : Fin (m - 1) → ℕ := fun r => u ⟨r.val + 1, by have := r.isLt; omega⟩
    have hsplit : ∑ i : Fin m, u i = u ⟨0, by omega⟩ + ∑ r : Fin (m - 1), u' r := by
      have hm1 : (m - 1) + 1 = m := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm1
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      rfl
    have hsum' : ∑ r : Fin (m - 1), u' r = (m - 1) * u ⟨0, by omega⟩ := by
      have : (m - 1) * u ⟨0, by omega⟩ + u ⟨0, by omega⟩ = m * u ⟨0, by omega⟩ := by
        have hm1 : (m - 1) + 1 = m := by omega
        calc (m - 1) * u ⟨0, by omega⟩ + u ⟨0, by omega⟩
            = ((m - 1) + 1) * u ⟨0, by omega⟩ := by ring
          _ = m * u ⟨0, by omega⟩ := by rw [hm1]
      omega
    have hall := hGfree (u ⟨0, by omega⟩) (hu _) u' (fun r => hu _) hsum'
    by_cases hj0 : j.val = 0
    · exact congrArg u (Fin.ext hj0)
    · have hj_eq : (⟨(⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (m - 1)).val + 1, by have := j.isLt; omega⟩ : Fin m) = j :=
        Fin.ext (by simp; omega)
      simpa [u', hj_eq] using hall ⟨j.val - 1, by have := j.isLt; omega⟩
  by_cases hinf : Infinite F
  · obtain ⟨ρ, hρ0, hρ⟩ := exists_good_rho_infinite F ((m - 1) * L)
    obtain ⟨H⟩ := qnet_signed F m L hm G hGle hsol ρ hρ0 (fun k hk1 hk2 => hρ k hk1 (by rw [← mul_assoc]; exact hk2))
    refine ⟨G.card, 1, hGcard, le_rfl, ?_, ?_⟩
    · exact Nat.one_le_pow _ _ (by omega)
    · simpa [D₀, mul_one] using (Nonempty.intro H)
  · haveI : Finite F := not_infinite_iff_finite.1 hinf
    letI : Fintype F := Fintype.ofFinite F
    obtain ⟨p, hchar⟩ := CharP.exists F
    haveI : CharP F p := hchar
    have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right fun h0 => by
      subst h0
      haveI : CharZero F := CharP.charP_to_charZero F
      haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
      exact not_finite F
    haveI : Fact p.Prime := ⟨hp⟩
    let s := Fintype.card F
    have hs2 : 2 ≤ s := Fintype.one_lt_card
    let K := (m - 1) * L
    let f := Nat.log s (2 * K + 1) + 2
    haveI : NeZero f := ⟨by dsimp [f]; omega⟩
    let E := FiniteField.Extension F p f
    letI : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = s ^ f := by
      dsimp only [E, s]
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Fintype.card_eq_nat_card]
    have hfinrank : Module.finrank F E = f := FiniteField.finrank_extension F p f
    -- Eˣ is cyclic of order s^f - 1 > 2 * K
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord : orderOf g = s ^ f - 1 := by
      classical
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
    have hsf_gt : 2 * K + 1 < s ^ f := by
      have h1 : 2 * K + 1 < s ^ (Nat.log s (2 * K + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < s) (2 * K + 1)
      have h2 : s ^ (Nat.log s (2 * K + 1) + 1) ≤ s ^ f :=
        Nat.pow_le_pow_right (by omega) (by dsimp [f]; omega)
      omega
    have hρ : ∀ k : ℕ, 0 < k → k ≤ 2 * (m - 1) * L → (g : E) ^ k ≠ 1 := by
      intro k hk1 hk2 hpow
      have hgpow : g ^ k = 1 := Units.ext (by simpa using hpow)
      have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgpow
      have hle : orderOf g ≤ k := Nat.le_of_dvd (by omega) hdvd
      have hk2' : k ≤ 2 * K := by dsimp [K]; rw [← mul_assoc]; exact hk2
      omega
    obtain ⟨HE⟩ := qnet_signed E m L hm G hGle hsol (g : E) g.ne_zero hρ
    obtain ⟨HF_cat⟩ := signed_descend F E HE
    have hr_eq : 1 * (Module.finrank F E) ^ (QNet m).nv = f ^ (m + 2) := by
      rw [one_mul, hfinrank]
    rw [hr_eq] at HF_cat
    obtain ⟨HF⟩ := qnet_absorb_catalyst hm (pow_pos (by dsimp [f]; omega) (m + 2)) HF_cat
    refine ⟨G.card, f ^ (m + 2), hGcard, Nat.one_le_pow _ _ (by dsimp [f]; omega), ?_, ⟨HF⟩⟩
    refine Nat.pow_le_pow_left ?_ (m + 2)
    have hlog_le : Nat.log s (2 * K + 1) ≤ Nat.log 2 (2 * K + 1) :=
      Nat.log_anti_left (by omega) hs2
    dsimp [f, K] at hlog_le ⊢
    rw [mul_assoc]
    omega

set_option maxHeartbeats 400000 in
/-- Catalyst-free (`r = 1`) signed rate 1 for `Q_m` over every field `F`: for every `ε > 0`,
there exist `q, D` with `2 ≤ D`, a signed restriction `(QNet m).Signed F q D 1`, and
`(1 - ε) * Real.log D ≤ Real.log q`. -/
theorem qnet_signed_rate_r1 (F : Type*) [Field F] (m : ℕ) (hm : 3 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q D : ℕ), 2 ≤ D ∧ Nonempty ((QNet m).Signed F q D 1) ∧
      (1 - ε) * Real.log (D : ℝ) ≤ Real.log (q : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · obtain ⟨q, r_cat, hq, hr1, _, ⟨H⟩⟩ := qnet_signed_block F m 1 1 hm le_rfl
    have hq1 : 1 ≤ q := by
      by_contra h0; push_neg at h0
      have : q = 0 := by omega
      rw [this, zero_mul] at hq; simp at hq
    have hD2 : 2 ≤ ((3 * m - 2) * ((m - 1) * 1 + 1) ^ 1 + 1) * r_cat := by
      have hm1 : 1 ≤ 3 * m - 2 := by omega
      have hB1 : 1 ≤ ((m - 1) * 1 + 1) ^ 1 := by rw [pow_one]; omega
      have : 2 ≤ (3 * m - 2) * ((m - 1) * 1 + 1) ^ 1 + 1 := by nlinarith
      exact le_trans this (Nat.le_mul_of_pos_right _ hr1)
    refine ⟨q, _, hD2, ⟨H⟩, ?_⟩
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
    have hlogD : 0 ≤ Real.log (((((3 * m - 2) * ((m - 1) * 1 + 1) ^ 1 + 1) * r_cat : ℕ) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hD2)
    nlinarith
  · push_neg at hε1
    let N₀ : ℕ := max 2 ⌈Real.exp (4 * Real.log (m : ℝ) / ε)⌉₊
    have hN₀2 : 2 ≤ N₀ := le_max_left _ _
    have hN₀1 : 1 ≤ N₀ := by omega
    have hN₀pos : (0 : ℝ) < (N₀ + 1 : ℕ) := by positivity
    have hlogN_ge : 4 * Real.log (m : ℝ) / ε ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) := by
      have h1 : Real.exp (4 * Real.log (m : ℝ) / ε) ≤ (N₀ : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
      have h2 : (N₀ : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (Real.le_log_iff_exp_le hN₀pos).2 (h1.trans h2)
    have hlogm_le : Real.log (m : ℝ) ≤ (ε / 4) * Real.log ((N₀ + 1 : ℕ) : ℝ) := by
      have := (div_le_iff₀ hε).1 hlogN_ge; linarith
    let B := (m - 1) * N₀ + 1
    have hB_le : (B : ℝ) ≤ (m : ℝ) * ((N₀ + 1 : ℕ) : ℝ) := by
      dsimp [B]; push_cast
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; nlinarith
    have hBpos : (0 : ℝ) < (B : ℝ) := by dsimp [B]; positivity
    have hlogB_le : Real.log (B : ℝ) ≤ (1 + ε / 4) * Real.log ((N₀ + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (B : ℝ) ≤ Real.log ((m : ℝ) * ((N₀ + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hBpos hB_le
      rw [Real.log_mul (by positivity) hN₀pos.ne'] at h1
      linarith
    let C := Real.log ((N₀ + 1 : ℕ) : ℝ)
    have hCpos : 0 < C := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀ + 1))
    let K_big : ℝ := 32 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) / (ε * C)
    let d : ℕ := max 2 ⌈K_big ^ 2 + 16 / ε⌉₊
    have hd2 : 2 ≤ d := le_max_left _ _
    have hdpos : (0 : ℝ) < d := by positivity
    have hd_ge : K_big ^ 2 + 16 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    obtain ⟨q, r_cat, hq, hr1, hr_le, ⟨H⟩⟩ := qnet_signed_block F m N₀ d hm hN₀1
    let L := B ^ d
    let D₀ := (3 * m - 2) * L + 1
    have hD2 : 2 ≤ D₀ * r_cat := by
      have h1 : 2 ≤ D₀ := by
        dsimp [D₀, L]
        have hB1 : 1 ≤ B := by dsimp [B]; omega
        have hm1 : 1 ≤ 3 * m - 2 := by omega
        have : 1 ≤ B ^ d := Nat.one_le_pow _ _ hB1
        nlinarith
      exact le_trans h1 (Nat.le_mul_of_pos_right _ hr1)
    refine ⟨q, D₀ * r_cat, hD2, ⟨H⟩, ?_⟩
    have hqpos : (0 : ℝ) < q := by
      by_contra h0; push_neg at h0
      have hq0 : q = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg q)
      rw [hq0, zero_mul] at hq
      have : 0 < (N₀ + 1) ^ d := pow_pos (by omega) d
      omega
    have hMpos : (0 : ℝ) < ((1 + d * N₀ ^ 2 : ℕ) : ℝ) := by positivity
    have hlogq : (d : ℝ) * C - Real.log ((1 + d * N₀ ^ 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) := by
      have h1 : (((N₀ + 1) ^ d : ℕ) : ℝ) ≤ (q : ℝ) * ((1 + d * N₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow, Real.log_mul hqpos.ne' hMpos.ne'] at h2
      linarith
    have hD0_le : (D₀ : ℝ) ≤ (3 * (m : ℝ)) * (B : ℝ) ^ d := by
      dsimp [D₀, L]; push_cast
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hsub : ((3 * m - 2 : ℕ) : ℝ) = 3 * (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hBd1 : (1 : ℝ) ≤ (B : ℝ) ^ d := one_le_pow₀ (by dsimp [B]; exact_mod_cast (by omega : 1 ≤ B))
      rw [hsub]; nlinarith
    have hD0pos : (0 : ℝ) < D₀ := by dsimp [D₀]; positivity
    have hrcat_pos : (0 : ℝ) < r_cat := by exact_mod_cast hr1
    have hlogD0 : Real.log (D₀ : ℝ) ≤ Real.log (3 * (m : ℝ)) + (d : ℝ) * Real.log (B : ℝ) := by
      have h1 := Real.log_le_log hD0pos hD0_le
      rw [Real.log_mul (by positivity) (pow_ne_zero d hBpos.ne'), Real.log_pow] at h1
      exact h1
    have hlog2_crude : ((Nat.log 2 (2 * (m - 1) * L + 1) + 2 : ℕ) : ℝ) ≤ ((d : ℝ) * (B : ℝ) + 3 * (m : ℝ)) := by
      have hnat : Nat.log 2 (2 * (m - 1) * L + 1) + 2 ≤ d * B + 3 * m := by
        have hlt_pow : 2 * (m - 1) * L + 1 < 2 ^ (d * B + 3 * m - 2) := by
          have hB_pow : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
          have hL_pow : L ≤ 2 ^ (d * B) := by
            calc L = B ^ d := rfl
              _ ≤ (2 ^ B) ^ d := Nat.pow_le_pow_left hB_pow d
              _ = 2 ^ (B * d) := (pow_mul 2 B d).symm
              _ = 2 ^ (d * B) := by rw [mul_comm]
          have hm_pow : 2 * m ≤ 2 ^ (3 * m - 2) := by
            have h1 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
            have h2 : 2 ^ (2 * m) ≤ 2 ^ (3 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hprod : 2 * (m - 1) * L + 1 < (2 * m) * 2 ^ (d * B) := by
            have h1 : 2 * (m - 1) + 1 < 2 * m := by omega
            have h2 : 2 * (m - 1) * L ≤ 2 * (m - 1) * 2 ^ (d * B) := Nat.mul_le_mul_left _ hL_pow
            have h3 : 1 ≤ 2 ^ (d * B) := Nat.one_le_pow _ _ (by omega)
            nlinarith
          calc 2 * (m - 1) * L + 1 < (2 * m) * 2 ^ (d * B) := hprod
            _ ≤ 2 ^ (3 * m - 2) * 2 ^ (d * B) := Nat.mul_le_mul_right _ hm_pow
            _ = 2 ^ (d * B + 3 * m - 2) := by rw [← pow_add]; congr 1; omega
        have hlog_lt : Nat.log 2 (2 * (m - 1) * L + 1) < d * B + 3 * m - 2 :=
          (Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 hlt_pow
        have h3m : 2 ≤ d * B + 3 * m := by omega
        omega
      exact_mod_cast hnat
    have hlog_le_2sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx => by
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    have hsqrt_d : K_big ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by positivity) hdpos.le]
      have : (0 : ℝ) ≤ 16 / ε := by positivity
      linarith
    have hK_mul : 32 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) ≤ ε * C * Real.sqrt d := by
      have h1 := (div_le_iff₀ (mul_pos hε hCpos)).1 hsqrt_d
      nlinarith
    have hK_sq : 32 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d ≤ ε * (d : ℝ) * C := by
      have h1 := mul_le_mul_of_nonneg_right hK_mul (Real.sqrt_nonneg d)
      have h2 : ε * C * Real.sqrt d * Real.sqrt d = ε * (d : ℝ) * C := by
        rw [mul_assoc, Real.mul_self_sqrt hdpos.le]; ring
      linarith
    have hX0 : 0 ≤ ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by positivity
    have htermA : Real.log ((1 + d * N₀ ^ 2 : ℕ) : ℝ) ≤ (ε / 8) * (d : ℝ) * C := by
      have hle1 : ((1 + d * N₀ ^ 2 : ℕ) : ℝ) ≤ (d : ℝ) * (B : ℝ) ^ 2 := by
        push_cast
        have hNB_nat : N₀ + 1 ≤ B := by
          dsimp [B]
          have hm2 : 2 ≤ m - 1 := by omega
          have : 1 * N₀ ≤ (m - 1) * N₀ := Nat.mul_le_mul_right N₀ (by omega)
          omega
        have hNB : (N₀ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hNB_nat
        have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        have hN0R : (2 : ℝ) ≤ N₀ := by exact_mod_cast hN₀2
        have hBsq : (N₀ : ℝ) ^ 2 + 1 ≤ (B : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h1 : Real.log ((1 + d * N₀ ^ 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) * (B : ℝ) ^ 2) :=
        (Real.log_le_log hMpos hle1).trans (hlog_le_2sqrt _ (by positivity))
      rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq hBpos.le, ← mul_assoc] at h1
      have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      have hB4 : (B : ℝ) ≤ ((B + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ B + 4)
      have hstep : 2 * Real.sqrt d * (B : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by
        have h1' : (B : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) := by nlinarith
        have h2' := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 2 * Real.sqrt d by positivity)
        have h3' : 2 * Real.sqrt d * (((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ)) =
            2 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by ring
        linarith
      linarith [h1, hstep, hK_sq, hX0]
    have htermB : Real.log (3 * (m : ℝ)) ≤ (ε / 8) * (d : ℝ) * C := by
      have h1 : Real.log (3 * (m : ℝ)) ≤ 3 * (m : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * (m : ℝ) by positivity); linarith
      have hsq1 : (1 : ℝ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt zero_le_one hdpos.le]; exact_mod_cast (by omega : 1 ≤ d)
      have hm_le : 3 * (m : ℝ) ≤ 3 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by
        have h1' : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 2)
        have h2' : (1 : ℝ) ≤ ((B + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ B + 4)
        have h3' : (1 : ℝ) ≤ ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by nlinarith
        have h4' : 3 * (m : ℝ) ≤ 3 * ((m + 2 : ℕ) : ℝ) := by linarith
        have h5' := mul_le_mul h4' h3' zero_le_one (by positivity)
        have h6' : 3 * ((m + 2 : ℕ) : ℝ) * (((B + 4 : ℕ) : ℝ) * Real.sqrt d) =
            3 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by ring
        linarith
      linarith [h1, hm_le, hK_sq, hX0]
    have htermC : Real.log (r_cat : ℝ) ≤ (ε / 4) * (d : ℝ) * C := by
      have h1 : Real.log (r_cat : ℝ) ≤ Real.log ((((Nat.log 2 (2 * (m - 1) * L + 1) + 2) ^ (m + 2) : ℕ) : ℝ)) :=
        Real.log_le_log hrcat_pos (by exact_mod_cast hr_le)
      rw [Nat.cast_pow, Real.log_pow] at h1
      have h2 : Real.log ((Nat.log 2 (2 * (m - 1) * L + 1) + 2 : ℕ) : ℝ) ≤
          Real.log ((d : ℝ) * (B : ℝ) + 3 * (m : ℝ)) :=
        Real.log_le_log (by positivity) hlog2_crude
      have h3 : (d : ℝ) * (B : ℝ) + 3 * (m : ℝ) ≤ (d : ℝ) * ((B + 4 : ℕ) : ℝ) ^ 2 := by
        push_cast
        have hmB_nat : m ≤ B + 1 := by
          dsimp [B]
          have : m - 1 ≤ (m - 1) * N₀ := Nat.le_mul_of_pos_right _ hN₀1
          omega
        have hmB : (m : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast hmB_nat
        have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        nlinarith
      have h4 : Real.log ((d : ℝ) * (B : ℝ) + 3 * (m : ℝ)) ≤ 2 * Real.sqrt ((d : ℝ) * ((B + 4 : ℕ) : ℝ) ^ 2) :=
        (Real.log_le_log (by positivity) h3).trans (hlog_le_2sqrt _ (by positivity))
      rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq (by positivity), ← mul_assoc] at h4
      have h5 : ((m + 2 : ℕ) : ℝ) * Real.log ((Nat.log 2 (2 * (m - 1) * L + 1) + 2 : ℕ) : ℝ) ≤
          ((m + 2 : ℕ) : ℝ) * (2 * Real.sqrt d * ((B + 4 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
      have h6 : ((m + 2 : ℕ) : ℝ) * (2 * Real.sqrt d * ((B + 4 : ℕ) : ℝ)) =
          2 * ((m + 2 : ℕ) : ℝ) * ((B + 4 : ℕ) : ℝ) * Real.sqrt d := by ring
      linarith [h1, h5, h6, hK_sq, hX0]
    have hlogProd : Real.log (((D₀ * r_cat : ℕ) : ℝ)) = Real.log (D₀ : ℝ) + Real.log (r_cat : ℝ) := by
      push_cast; exact Real.log_mul hD0pos.ne' hrcat_pos.ne'
    rw [hlogProd]
    have hDtot : Real.log (D₀ : ℝ) + Real.log (r_cat : ℝ) ≤ (1 + 5 * ε / 8) * (d : ℝ) * C := by
      have hmulB : (d : ℝ) * Real.log (B : ℝ) ≤ (d : ℝ) * ((1 + ε / 4) * C) :=
        mul_le_mul_of_nonneg_left hlogB_le hdpos.le
      have hring : (d : ℝ) * ((1 + ε / 4) * C) = (1 + ε / 4) * (d : ℝ) * C := by ring
      linarith [hlogD0, htermB, htermC, hmulB, hring]
    have h1me : 0 ≤ 1 - ε := by linarith
    have hprod_le : (1 - ε) * (Real.log (D₀ : ℝ) + Real.log (r_cat : ℝ)) ≤
        (1 - ε) * ((1 + 5 * ε / 8) * (d : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hDtot h1me
    have hquad : (1 - ε) * (1 + 5 * ε / 8) ≤ 1 - ε / 8 := by nlinarith
    have hquad' : (1 - ε) * ((1 + 5 * ε / 8) * (d : ℝ) * C) ≤ (1 - ε / 8) * (d : ℝ) * C := by
      have : (0 : ℝ) ≤ (d : ℝ) * C := by positivity
      nlinarith
    linarith

/-- **Theorem 5 (Signed rate 1 for `Q_m` over every field `F`).**
For every field `F` (finite or infinite) and every `m ≥ 3`, every rate below `1` is
signed-achievable for `Q_m` on `K_{2,m}` with `r = 1`. -/
theorem thm_signed_qm (F : Type*) [Field F] (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).SignedAchievable F 1 := by
  intro ε hε
  obtain ⟨q, D, hD2, hH, hrate⟩ := qnet_signed_rate_r1 F m hm ε hε
  refine ⟨q, D, 1, hD2, le_rfl, hH, ?_, ?_⟩
  · unfold log2; rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hrate (Real.log_nonneg one_le_two)
  · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
    exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D)))
      (Real.log_nonneg one_le_two))

end FieldLift

/-! ### Step 3: Proposition 7 — Signed rate `ω(F) / (2 * (ω(F) - 1))` for `E₀₁ ⊗ K₃` -/

section SignedK23

/-- Tensor rank bound `MatMulRankLe F n N`: the `n × n × n` matrix multiplication tensor
`⟨n, n, n⟩` over `F` is a restriction of the unit tensor `⟨N⟩` of size `N` on three legs, i.e.,
there exist `A, B, C : Fin n × Fin n → Fin N → F` such that
`∑ r : Fin N, A (i₁, j₁) r * B (i₂, j₂) r * C (i₃, j₃) r = [j₁ = i₂ ∧ j₂ = i₃ ∧ j₃ = i₁]`. -/
def MatMulRankLe (F : Type*) [Field F] (n N : ℕ) : Prop :=
  ∃ (A B C : (Fin n × Fin n) → Fin N → F),
    ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin n),
      ∑ r : Fin N, A (i₁, j₁) r * B (i₂, j₂) r * C (i₃, j₃) r =
        if j₁ = i₂ ∧ j₂ = i₃ ∧ j₃ = i₁ then 1 else 0

/-- `ω` is an achievable matrix multiplication exponent over `F` if `2 ≤ ω` and for every `δ > 0`
there exists `n₀` such that for all `n ≥ n₀`, `⟨n, n, n⟩` has tensor rank over `F` at most `⌊n^(ω + δ)⌋`. -/
def IsMatMulExponent (F : Type*) [Field F] (ω : ℝ) : Prop :=
  2 ≤ ω ∧ ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    MatMulRankLe F n ⌊(n : ℝ) ^ (ω + δ)⌋₊

/-- Routing 0/1 signed restriction of the three pairwise middle keys `(B, C, E)` of alphabet `D²`
from `W_{K_{2,3}}(D², 1)` over any field `F`: each hub routes one half of each of `B, C, E`. -/
private abbrev PairwiseNet : Net where
  nv := 5
  b := 6
  a := 3
  src := K23.src
  dst := K23.dst
  sees := fun i =>
    match i with
    | ⟨0, _⟩ => {2, 3} -- B
    | ⟨1, _⟩ => {2, 4} -- C
    | ⟨2, _⟩ => {3, 4} -- E

theorem pairwise_routing_signed (F : Type*) [Field F] (D : ℕ) :
    Nonempty (PairwiseNet.Signed F (D ^ 2) (D ^ 2) 1) := by
  -- Identify Fin (D^2) with Fin D × Fin D; wire (h, j) carries the h-th half of the two keys seen by j:
  -- j=2 sees (B, C); j=3 sees (B, E); j=4 sees (C, E)
  let e2 : Fin (D ^ 2) ≃ Fin D × Fin D := (finCongr (pow_two D)).trans finProdFinEquiv.symm
  -- Wire (0, 2)=e0: (B₀, C₀); (0, 3)=e1: (B₀, E₀); (0, 4)=e2: (C₀, E₀)
  -- Wire (1, 2)=e3: (B₁, C₁); (1, 3)=e4: (B₁, E₁); (1, 4)=e5: (C₁, E₁)
  -- Hub 0 checks: e0.1 = e1.1 (= B₀), e0.2 = e2.1 (= C₀), e1.2 = e2.2 (= E₀).
  -- Hub 1 checks: e3.1 = e4.1 (= B₁), e3.2 = e5.1 (= C₁), e4.2 = e5.2 (= E₁).
  -- Middle node 2 outputs B = (e0.1, e3.1), C = (e0.2, e3.2).
  -- Middle node 3 outputs B = (e1.1, e4.1), E = (e1.2, e4.2).
  -- Middle node 4 outputs C = (e2.1, e5.1), E = (e2.2, e5.2).
  let enc : (Fin 3 → Fin (D ^ 2)) → (Fin 6 → Fin (D ^ 2)) := fun μ e =>
    match e with
    | ⟨0, _⟩ => e2.symm ((e2 (μ 0)).1, (e2 (μ 1)).1)
    | ⟨1, _⟩ => e2.symm ((e2 (μ 0)).1, (e2 (μ 2)).1)
    | ⟨2, _⟩ => e2.symm ((e2 (μ 1)).1, (e2 (μ 2)).1)
    | ⟨3, _⟩ => e2.symm ((e2 (μ 0)).2, (e2 (μ 1)).2)
    | ⟨4, _⟩ => e2.symm ((e2 (μ 0)).2, (e2 (μ 2)).2)
    | ⟨5, _⟩ => e2.symm ((e2 (μ 1)).2, (e2 (μ 2)).2)
  refine ⟨{
    M := fun v x τ _ =>
      @ite F (∃ μ : Fin 3 → Fin (D ^ 2),
          (∀ i : PairwiseNet.Seen v, x i = μ i.1) ∧
          (∀ e : PairwiseNet.Inc v, τ e = enc μ e.1)) (Classical.propDecidable _) 1 0
    eq := fun x => by
      simp only [Fin.sum_univ_one]
      have hprod : ∀ t : Fin PairwiseNet.b → Fin (D ^ 2),
          (∏ v : Fin PairwiseNet.nv, @ite F (∃ μ : Fin 3 → Fin (D ^ 2),
              (∀ i : PairwiseNet.Seen v, x v i = μ i.1) ∧
              (∀ e : PairwiseNet.Inc v, PairwiseNet.localIn t v e = enc μ e.1)) (Classical.propDecidable _) 1 0) =
          @ite F (∃ μ : Fin 3 → Fin (D ^ 2), (∀ v (i : PairwiseNet.Seen v), x v i = μ i.1) ∧ t = enc μ)
            (Classical.propDecidable _) 1 0 := fun t => by
        have hiff : (∀ v : Fin PairwiseNet.nv, ∃ μ : Fin 3 → Fin (D ^ 2),
              (∀ i : PairwiseNet.Seen v, x v i = μ i.1) ∧
              (∀ e : PairwiseNet.Inc v, PairwiseNet.localIn t v e = enc μ e.1)) ↔
            (∃ μ : Fin 3 → Fin (D ^ 2), (∀ v (i : PairwiseNet.Seen v), x v i = μ i.1) ∧ t = enc μ) := by
          constructor
          · intro hall
            -- Extract μ₀ from v = 0, μ₁ from v = 1, and combine halves!
            obtain ⟨μ₀, _, h0⟩ := hall 0
            obtain ⟨μ₁, _, h1⟩ := hall 1
            obtain ⟨μ₂, hx2, h2⟩ := hall 2
            obtain ⟨μ₃, hx3, h3⟩ := hall 3
            obtain ⟨μ₄, hx4, h4⟩ := hall 4
            let μ : Fin 3 → Fin (D ^ 2) := fun i => e2.symm ((e2 (μ₀ i)).1, (e2 (μ₁ i)).2)
            have ht0 : t 0 = enc μ 0 := by
              have := h0 ⟨⟨0, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht1 : t 1 = enc μ 1 := by
              have := h0 ⟨⟨1, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht2 : t 2 = enc μ 2 := by
              have := h0 ⟨⟨2, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht3 : t 3 = enc μ 3 := by
              have := h1 ⟨⟨3, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht4 : t 4 = enc μ 4 := by
              have := h1 ⟨⟨4, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht5 : t 5 = enc μ 5 := by
              have := h1 ⟨⟨5, by decide⟩, by simp [PairwiseNet, K23, k2mSrc]⟩; simp [PairwiseNet, Net.localIn, enc, μ] at this ⊢; exact this
            have ht : t = enc μ := funext fun e => by fin_cases e <;> assumption
            -- Match middle nodes' μ₂, μ₃, μ₄ with μ on their seen messages
            have h20 : μ₂ 0 = μ 0 := by
              have ha := congrArg (fun z => (e2 z).1) ((h2 ⟨⟨0, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht0)
              have hb := congrArg (fun z => (e2 z).1) ((h2 ⟨⟨3, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht3)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            have h21 : μ₂ 1 = μ 1 := by
              have ha := congrArg (fun z => (e2 z).2) ((h2 ⟨⟨0, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht0)
              have hb := congrArg (fun z => (e2 z).2) ((h2 ⟨⟨3, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht3)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            have h30 : μ₃ 0 = μ 0 := by
              have ha := congrArg (fun z => (e2 z).1) ((h3 ⟨⟨1, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht1)
              have hb := congrArg (fun z => (e2 z).1) ((h3 ⟨⟨4, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht4)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            have h32 : μ₃ 2 = μ 2 := by
              have ha := congrArg (fun z => (e2 z).2) ((h3 ⟨⟨1, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht1)
              have hb := congrArg (fun z => (e2 z).2) ((h3 ⟨⟨4, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht4)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            have h41 : μ₄ 1 = μ 1 := by
              have ha := congrArg (fun z => (e2 z).1) ((h4 ⟨⟨2, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht2)
              have hb := congrArg (fun z => (e2 z).1) ((h4 ⟨⟨5, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht5)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            have h42 : μ₄ 2 = μ 2 := by
              have ha := congrArg (fun z => (e2 z).2) ((h4 ⟨⟨2, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht2)
              have hb := congrArg (fun z => (e2 z).2) ((h4 ⟨⟨5, by decide⟩, by simp [PairwiseNet, K23, k2mDst]⟩).symm.trans ht5)
              simp [enc, Net.localIn] at ha hb
              exact e2.injective (Prod.ext ha hb)
            refine ⟨μ, fun v i => ?_, ht⟩
            rcases i with ⟨i, hi⟩
            fin_cases v
            · fin_cases i <;> simp [PairwiseNet] at hi
            · fin_cases i <;> simp [PairwiseNet] at hi
            · fin_cases i
              · exact (hx2 ⟨⟨0, by decide⟩, hi⟩).trans h20
              · exact (hx2 ⟨⟨1, by decide⟩, hi⟩).trans h21
              · simp [PairwiseNet] at hi
            · fin_cases i
              · exact (hx3 ⟨⟨0, by decide⟩, hi⟩).trans h30
              · simp [PairwiseNet] at hi
              · exact (hx3 ⟨⟨2, by decide⟩, hi⟩).trans h32
            · fin_cases i
              · simp [PairwiseNet] at hi
              · exact (hx4 ⟨⟨1, by decide⟩, hi⟩).trans h41
              · exact (hx4 ⟨⟨2, by decide⟩, hi⟩).trans h42
          · rintro ⟨μ, hμ, rfl⟩ v
            exact ⟨μ, fun i => hμ v i, fun _ => rfl⟩
        by_cases h : ∃ μ : Fin 3 → Fin (D ^ 2), (∀ v (i : PairwiseNet.Seen v), x v i = μ i.1) ∧ t = enc μ
        · rw [if_pos h]
          exact Finset.prod_eq_one fun v _ => if_pos (hiff.2 h v)
        · rw [if_neg h]
          have hnot : ¬ ∀ v, ∃ μ : Fin 3 → Fin (D ^ 2),
              (∀ i : PairwiseNet.Seen v, x v i = μ i.1) ∧
              (∀ e : PairwiseNet.Inc v, PairwiseNet.localIn t v e = enc μ e.1) := fun hall => h (hiff.1 hall)
          obtain ⟨v, hv⟩ := Classical.not_forall.1 hnot
          exact Finset.prod_eq_zero (mem_univ v) (if_neg hv)
      simp_rw [hprod]
      by_cases hc : PairwiseNet.Consistent (D ^ 2) x
      · rw [if_pos hc]
        obtain ⟨μ, hμ⟩ := hc
        have hiff : ∀ t, (∃ μ', (∀ v (i : PairwiseNet.Seen v), x v i = μ' i.1) ∧ t = enc μ') ↔ t = enc μ := by
          intro t; constructor
          · rintro ⟨μ', hμ', rfl⟩
            have hμeq : μ' = μ := funext fun i => by
              fin_cases i
              · exact (hμ' 2 ⟨⟨0, by decide⟩, by decide⟩).symm.trans (hμ 2 ⟨⟨0, by decide⟩, by decide⟩)
              · exact (hμ' 2 ⟨⟨1, by decide⟩, by decide⟩).symm.trans (hμ 2 ⟨⟨1, by decide⟩, by decide⟩)
              · exact (hμ' 3 ⟨⟨2, by decide⟩, by decide⟩).symm.trans (hμ 3 ⟨⟨2, by decide⟩, by decide⟩)
            rw [hμeq]
          · rintro rfl; exact ⟨μ, hμ, rfl⟩
        have hstep : ∀ t, @ite F (∃ μ', (∀ v (i : PairwiseNet.Seen v), x v i = μ' i.1) ∧ t = enc μ')
            (Classical.propDecidable _) 1 0 = if t = enc μ then 1 else 0 := fun t => by
          by_cases ht : t = enc μ
          · rw [if_pos ((hiff t).2 ht), if_pos ht]
          · rw [if_neg (fun h => ht ((hiff t).1 h)), if_neg ht]
        simp_rw [hstep, Finset.sum_ite_eq', mem_univ, ite_true]
      · rw [if_neg hc]
        have hnot : ∀ t, ¬ ∃ μ', (∀ v (i : PairwiseNet.Seen v), x v i = μ' i.1) ∧ t = enc μ' := by
          rintro t ⟨μ', hμ', _⟩; exact hc ⟨μ', hμ'⟩
        have hstep : ∀ t, @ite F (∃ μ', (∀ v (i : PairwiseNet.Seen v), x v i = μ' i.1) ∧ t = enc μ')
            (Classical.propDecidable _) 1 0 = 0 := fun t => if_neg (hnot t)
        simp_rw [hstep, Finset.sum_const_zero] }⟩

set_option maxHeartbeats 400000 in
/-- Finite-block signed restriction for `E₀₁ ⊗ K₃` on `K_{2,3}` combining:
- `k₁` copies of `Q_3(q) ≤ W_{K_{2,3}}(D, 1)` (giving hub key `A` of alphabet `q^{k₁}` and middle unit
  tensor of size `N = q^{2 k₁}`),
- `MatMulRankLe F n N` (converting the middle unit tensor of size `N` into `⟨n, n, n⟩` = pairwise
  keys `(B, C, E)` of alphabet `n`), and
- `k₂` copies of pairwise routing `PairwiseNet(D^2) ≤ W_{K_{2,3}}(D^2, 1)` (giving `(B, C, E)` of
  alphabet `D^{2 k₂}`).
Result: `K23.Signed F (min (q^k₁) (n * D^(2*k₂))) (D^(k₁ + 2*k₂)) 1`. -/
theorem k23_signed_block {F : Type*} [Field F] {q D n k₁ k₂ : ℕ}
    (HQ : (QNet 3).Signed F q D 1)
    (hMM : MatMulRankLe F n (q ^ (2 * k₁))) :
    Nonempty (K23.Signed F (min (q ^ k₁) (n * D ^ (2 * k₂))) (D ^ (k₁ + 2 * k₂)) 1) := by
  -- Step 1: Take k₁ copies of HQ (giving A of size q^k₁ and middle key of size N = q^(2*k₁) on D^k₁)
  -- and k₂ copies of pairwise_routing_signed F D (giving B, C, E of size D^(2*k₂) on D^(2*k₂)).
  -- Build the k-fold power of a Signed restriction directly by induction on k:
  have hpow_Q : ∀ k : ℕ, Nonempty ((QNet 3).Signed F (q ^ k) (D ^ k) 1) := by
    classical
    intro k; induction k with
    | zero =>
      refine ⟨{
        M := fun _ _ _ _ => 1
        eq := fun x => by
          have hcons : (QNet 3).Consistent (q ^ 0) x :=
            ⟨fun _ => ⟨0, by simp⟩, fun v i => Fin.ext (Nat.lt_one_iff.1 (by simpa using (x v i).isLt))⟩
          rw [if_pos hcons]
          simp only [Fin.sum_univ_one, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero, one_pow]
          simp }⟩
    | succ k ih =>
      obtain ⟨Hk⟩ := ih
      let eQ : Fin (q ^ (k + 1)) ≃ Fin (q ^ k) × Fin q := (finCongr (pow_succ q k)).trans finProdFinEquiv.symm
      let eD : Fin (D ^ (k + 1)) ≃ Fin (D ^ k) × Fin D := (finCongr (pow_succ D k)).trans finProdFinEquiv.symm
      refine ⟨{
        M := fun v x τ _ =>
          Hk.M v (fun i => (eQ (x i)).1) (fun e => (eD (τ e)).1) 0 *
          HQ.M v (fun i => (eQ (x i)).2) (fun e => (eD (τ e)).2) 0
        eq := fun x => by
          have hdem : (if (QNet 3).Consistent (q ^ (k + 1)) x then (1 : F) else 0) =
              (if (QNet 3).Consistent (q ^ k) (fun v i => (eQ (x v i)).1) then (1 : F) else 0) *
              (if (QNet 3).Consistent q (fun v i => (eQ (x v i)).2) then (1 : F) else 0) := by
            have hiff : (QNet 3).Consistent (q ^ (k + 1)) x ↔
                (QNet 3).Consistent (q ^ k) (fun v i => (eQ (x v i)).1) ∧
                (QNet 3).Consistent q (fun v i => (eQ (x v i)).2) := by
              constructor
              · rintro ⟨μ, hμ⟩
                exact ⟨⟨fun i => (eQ (μ i)).1, fun v i => by dsimp only; rw [hμ v i]⟩,
                       ⟨fun i => (eQ (μ i)).2, fun v i => by dsimp only; rw [hμ v i]⟩⟩
              · rintro ⟨⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩
                exact ⟨fun i => eQ.symm (μ₁ i, μ₂ i), fun v i => eQ.injective (by
                  dsimp only; rw [eQ.apply_symm_apply]; exact Prod.ext (h₁ v i) (h₂ v i))⟩
            rw [hiff]; split_ifs <;> simp_all
          rw [hdem, Hk.eq, HQ.eq]
          simp only [Fin.sum_univ_one]
          let eT : (Fin 6 → Fin (D ^ (k + 1))) ≃ (Fin 6 → Fin (D ^ k)) × (Fin 6 → Fin D) :=
            (Equiv.arrowCongr (Equiv.refl _) eD).trans (Equiv.arrowProdEquivProdArrow _ _ _)
          symm
          rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp_rw [Finset.prod_mul_distrib]
          have harg : ∀ t₁ t₂,
              (∏ v : Fin 5, Hk.M v (fun i => (eQ (x v i)).1) (fun e => (eD ((QNet 3).localIn (eT.symm (t₁, t₂)) v e)).1) 0) *
              (∏ v : Fin 5, HQ.M v (fun i => (eQ (x v i)).2) (fun e => (eD ((QNet 3).localIn (eT.symm (t₁, t₂)) v e)).2) 0) =
              (∏ v : Fin 5, Hk.M v (fun i => (eQ (x v i)).1) ((QNet 3).localIn t₁ v) 0) *
              (∏ v : Fin 5, HQ.M v (fun i => (eQ (x v i)).2) ((QNet 3).localIn t₂ v) 0) := fun t₁ t₂ => by
            congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;> (congr 1; funext e; simp [eT, Net.localIn])
          simp_rw [harg, ← Finset.mul_sum, ← Finset.sum_mul] }⟩
  have hpow_P : ∀ k : ℕ, Nonempty (PairwiseNet.Signed F (D ^ (2 * k)) (D ^ (2 * k)) 1) := by
    classical
    intro k; induction k with
    | zero =>
      refine ⟨{
        M := fun _ _ _ _ => 1
        eq := fun x => by
          have hcons : PairwiseNet.Consistent (D ^ (2 * 0)) x :=
            ⟨fun _ => ⟨0, by simp⟩, fun v i => Fin.ext (Nat.lt_one_iff.1 (by simpa using (x v i).isLt))⟩
          rw [if_pos hcons]
          simp only [Fin.sum_univ_one, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_zero, pow_zero, one_pow]
          simp }⟩
    | succ k ih =>
      obtain ⟨Hk⟩ := ih
      obtain ⟨H1⟩ := pairwise_routing_signed F D
      have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      let eP : Fin (D ^ (2 * (k + 1))) ≃ Fin (D ^ (2 * k)) × Fin (D ^ 2) :=
        (finCongr (by rw [hexp, pow_add])).trans finProdFinEquiv.symm
      refine ⟨{
        M := fun v x τ _ =>
          Hk.M v (fun i => (eP (x i)).1) (fun e => (eP (τ e)).1) 0 *
          H1.M v (fun i => (eP (x i)).2) (fun e => (eP (τ e)).2) 0
        eq := fun x => by
          have hdem : (if PairwiseNet.Consistent (D ^ (2 * (k + 1))) x then (1 : F) else 0) =
              (if PairwiseNet.Consistent (D ^ (2 * k)) (fun v i => (eP (x v i)).1) then (1 : F) else 0) *
              (if PairwiseNet.Consistent (D ^ 2) (fun v i => (eP (x v i)).2) then (1 : F) else 0) := by
            have hiff : PairwiseNet.Consistent (D ^ (2 * (k + 1))) x ↔
                PairwiseNet.Consistent (D ^ (2 * k)) (fun v i => (eP (x v i)).1) ∧
                PairwiseNet.Consistent (D ^ 2) (fun v i => (eP (x v i)).2) := by
              constructor
              · rintro ⟨μ, hμ⟩
                exact ⟨⟨fun i => (eP (μ i)).1, fun v i => by dsimp only; rw [hμ v i]⟩,
                       ⟨fun i => (eP (μ i)).2, fun v i => by dsimp only; rw [hμ v i]⟩⟩
              · rintro ⟨⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩
                exact ⟨fun i => eP.symm (μ₁ i, μ₂ i), fun v i => eP.injective (by
                  dsimp only; rw [eP.apply_symm_apply]; exact Prod.ext (h₁ v i) (h₂ v i))⟩
            rw [hiff]; split_ifs <;> simp_all
          rw [hdem, Hk.eq, H1.eq]
          simp only [Fin.sum_univ_one]
          let eT : (Fin PairwiseNet.b → Fin (D ^ (2 * (k + 1)))) ≃ (Fin PairwiseNet.b → Fin (D ^ (2 * k))) × (Fin PairwiseNet.b → Fin (D ^ 2)) :=
            (Equiv.arrowCongr (Equiv.refl _) eP).trans (Equiv.arrowProdEquivProdArrow _ _ _)
          symm
          rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          simp_rw [Finset.prod_mul_distrib]
          have harg : ∀ t₁ t₂,
              (∏ v : Fin 5, Hk.M v (fun i => (eP (x v i)).1) (fun e => (eP (PairwiseNet.localIn (eT.symm (t₁, t₂)) v e)).1) 0) *
              (∏ v : Fin 5, H1.M v (fun i => (eP (x v i)).2) (fun e => (eP (PairwiseNet.localIn (eT.symm (t₁, t₂)) v e)).2) 0) =
              (∏ v : Fin 5, Hk.M v (fun i => (eP (x v i)).1) (PairwiseNet.localIn t₁ v) 0) *
              (∏ v : Fin 5, H1.M v (fun i => (eP (x v i)).2) (PairwiseNet.localIn t₂ v) 0) := fun t₁ t₂ => by
            congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;> (congr 1; funext e; simp [eT, Net.localIn])
          simp_rw [harg, ← Finset.mul_sum, ← Finset.sum_mul] }⟩
  obtain ⟨HQk⟩ := hpow_Q k₁
  obtain ⟨HPk⟩ := hpow_P k₂
  obtain ⟨A_mm, B_mm, C_mm, hMM_eq⟩ := hMM
  -- Combine HQk (with MM tensor applied on middle nodes) and HPk, then shrink to q_fin = min(q^k₁, n * D^(2*k₂))
  let q_fin := min (q ^ k₁) (n * D ^ (2 * k₂))
  let eWire : Fin (D ^ (k₁ + 2 * k₂)) ≃ Fin (D ^ k₁) × Fin (D ^ (2 * k₂)) :=
    (finCongr (pow_add D k₁ (2 * k₂))).trans finProdFinEquiv.symm
  let eN : Fin (q ^ (2 * k₁)) ≃ Fin (q ^ k₁) × Fin (q ^ k₁) :=
    (finCongr (by rw [two_mul, pow_add])).trans finProdFinEquiv.symm
  let eMid : Fin (n * D ^ (2 * k₂)) ≃ Fin n × Fin (D ^ (2 * k₂)) := finProdFinEquiv.symm
  -- Embed Fin q_fin into Fin (q^k₁) and Fin (n * D^(2*k₂))
  let embA (a : Fin q_fin) : Fin (q ^ k₁) := ⟨a.val, lt_of_lt_of_le a.isLt (min_le_left _ _)⟩
  let embP (b : Fin q_fin) : Fin (n * D ^ (2 * k₂)) := ⟨b.val, lt_of_lt_of_le b.isLt (min_le_right _ _)⟩
  -- For a middle node v ∈ {2, 3, 4}, its K23.Out q_fin v has two keys, split via eMid into (Fin n) and (Fin D^(2*k₂)):
  -- v=2 sees (B=1, C=2); v=3 sees (B=1, E=3); v=4 sees (C=2, E=3).
  -- PairwiseNet: v=2 sees (0, 1); v=3 sees (0, 2); v=4 sees (1, 2).
  have h00 : (0 : Fin 5) ∈ K23.sees ⟨0, by decide⟩ := by decide
  have h10 : (1 : Fin 5) ∈ K23.sees ⟨0, by decide⟩ := by decide
  have h21 : (2 : Fin 5) ∈ K23.sees ⟨1, by decide⟩ := by decide
  have h22 : (2 : Fin 5) ∈ K23.sees ⟨2, by decide⟩ := by decide
  have h31 : (3 : Fin 5) ∈ K23.sees ⟨1, by decide⟩ := by decide
  have h33 : (3 : Fin 5) ∈ K23.sees ⟨3, by decide⟩ := by decide
  have h42 : (4 : Fin 5) ∈ K23.sees ⟨2, by decide⟩ := by decide
  have h43 : (4 : Fin 5) ∈ K23.sees ⟨3, by decide⟩ := by decide
  have hPairToK23 : ∀ (v : Fin 5) (i : Fin PairwiseNet.a),
      v ∈ PairwiseNet.sees i → v ∈ K23.sees ⟨i.val + 1, by have := i.isLt; show i.val + 1 < 4; exact Nat.succ_lt_succ this⟩ := by
    intro v i; fin_cases v <;> fin_cases i <;> decide
  let toPairOut (v : Fin 5) (xv : K23.Out q_fin v) : PairwiseNet.Out (D ^ (2 * k₂)) v := fun ⟨i, hi⟩ =>
    (eMid (embP (xv ⟨⟨i.val + 1, by have := i.isLt; show i.val + 1 < 4; exact Nat.succ_lt_succ this⟩, hPairToK23 v i hi⟩))).2
  let MQ_comp (v : Fin 5) (xv : K23.Out q_fin v) (τ : (QNet 3).Inc v → Fin (D ^ k₁)) : F :=
    match v with
    | ⟨0, _⟩ => HQk.M 0 (fun _ => embA (xv ⟨⟨0, by decide⟩, h00⟩)) τ 0
    | ⟨1, _⟩ => HQk.M 1 (fun _ => embA (xv ⟨⟨0, by decide⟩, h10⟩)) τ 0
    | ⟨2, _⟩ =>
      let b2 := (eMid (embP (xv ⟨⟨1, by decide⟩, h21⟩))).1
      let c2 := (eMid (embP (xv ⟨⟨2, by decide⟩, h22⟩))).1
      ∑ r : Fin (q ^ (2 * k₁)), A_mm (c2, b2) r *
        HQk.M 2 (fun i => if i.1.val = 1 then (eN r).1 else (eN r).2) τ 0
    | ⟨3, _⟩ =>
      let b3 := (eMid (embP (xv ⟨⟨1, by decide⟩, h31⟩))).1
      let e3 := (eMid (embP (xv ⟨⟨3, by decide⟩, h33⟩))).1
      ∑ r : Fin (q ^ (2 * k₁)), B_mm (b3, e3) r *
        HQk.M 3 (fun i => if i.1.val = 1 then (eN r).1 else (eN r).2) τ 0
    | ⟨4, _⟩ =>
      let c4 := (eMid (embP (xv ⟨⟨2, by decide⟩, h42⟩))).1
      let e4 := (eMid (embP (xv ⟨⟨3, by decide⟩, h43⟩))).1
      ∑ r : Fin (q ^ (2 * k₁)), C_mm (e4, c4) r *
        HQk.M 4 (fun i => if i.1.val = 1 then (eN r).1 else (eN r).2) τ 0
  -- Contraction of MQ_comp over t₁ : Fin 6 → Fin (D^k₁)
  have hMQ_eq : ∀ x : (∀ v, K23.Out q_fin v),
      (∑ t₁ : Fin 6 → Fin (D ^ k₁), ∏ v : Fin 5, MQ_comp v (x v) ((QNet 3).localIn t₁ v)) =
      if (x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩) ∧
         ((eMid (embP (x 2 ⟨⟨1, by decide⟩, h21⟩))).1 = (eMid (embP (x 3 ⟨⟨1, by decide⟩, h31⟩))).1) ∧
         ((eMid (embP (x 2 ⟨⟨2, by decide⟩, h22⟩))).1 = (eMid (embP (x 4 ⟨⟨2, by decide⟩, h42⟩))).1) ∧
         ((eMid (embP (x 3 ⟨⟨3, by decide⟩, h33⟩))).1 = (eMid (embP (x 4 ⟨⟨3, by decide⟩, h43⟩))).1)
      then 1 else 0 := by
    intro x
    let b2 := (eMid (embP (x 2 ⟨⟨1, by decide⟩, h21⟩))).1
    let c2 := (eMid (embP (x 2 ⟨⟨2, by decide⟩, h22⟩))).1
    let b3 := (eMid (embP (x 3 ⟨⟨1, by decide⟩, h31⟩))).1
    let e3 := (eMid (embP (x 3 ⟨⟨3, by decide⟩, h33⟩))).1
    let c4 := (eMid (embP (x 4 ⟨⟨2, by decide⟩, h42⟩))).1
    let e4 := (eMid (embP (x 4 ⟨⟨3, by decide⟩, h43⟩))).1
    -- Expand ∏ v : Fin 5 into v=0,1,2,3,4 and pull out ∑ r₂, ∑ r₃, ∑ r₄
    have hexp : ∀ t₁ : Fin 6 → Fin (D ^ k₁),
        (∏ v : Fin 5, MQ_comp v (x v) ((QNet 3).localIn t₁ v)) =
        ∑ r₂ : Fin (q ^ (2 * k₁)), ∑ r₃ : Fin (q ^ (2 * k₁)), ∑ r₄ : Fin (q ^ (2 * k₁)),
          (A_mm (c2, b2) r₂ * B_mm (b3, e3) r₃ * C_mm (e4, c4) r₄) *
          (HQk.M 0 (fun _ => embA (x 0 ⟨⟨0, by decide⟩, h00⟩)) ((QNet 3).localIn t₁ 0) 0 *
           HQk.M 1 (fun _ => embA (x 1 ⟨⟨0, by decide⟩, h10⟩)) ((QNet 3).localIn t₁ 1) 0 *
           HQk.M 2 (fun i => if i.1.val = 1 then (eN r₂).1 else (eN r₂).2) ((QNet 3).localIn t₁ 2) 0 *
           HQk.M 3 (fun i => if i.1.val = 1 then (eN r₃).1 else (eN r₃).2) ((QNet 3).localIn t₁ 3) 0 *
           HQk.M 4 (fun i => if i.1.val = 1 then (eN r₄).1 else (eN r₄).2) ((QNet 3).localIn t₁ 4) 0) := fun t₁ => by
      rw [Fin.prod_univ_five]
      dsimp only [MQ_comp, b2, c2, b3, e3, c4, e4]
      have h3sum : ∀ (u : F) (f₂ f₃ f₄ : Fin (q ^ (2 * k₁)) → F),
          u * (∑ r₂, f₂ r₂) * (∑ r₃, f₃ r₃) * (∑ r₄, f₄ r₄) =
          ∑ r₂, ∑ r₃, ∑ r₄, u * f₂ r₂ * f₃ r₃ * f₄ r₄ := fun u f₂ f₃ f₄ => by
        symm
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h3sum]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₄ _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ r₂ : Fin (q ^ (2 * k₁)),
        (∑ t₁, ∑ r₃, ∑ r₄,
          (A_mm (c2, b2) r₂ * B_mm (b3, e3) r₃ * C_mm (e4, c4) r₄) *
          (HQk.M 0 (fun _ => embA (x 0 ⟨⟨0, by decide⟩, h00⟩)) ((QNet 3).localIn t₁ 0) 0 *
           HQk.M 1 (fun _ => embA (x 1 ⟨⟨0, by decide⟩, h10⟩)) ((QNet 3).localIn t₁ 1) 0 *
           HQk.M 2 (fun i => if i.1.val = 1 then (eN r₂).1 else (eN r₂).2) ((QNet 3).localIn t₁ 2) 0 *
           HQk.M 3 (fun i => if i.1.val = 1 then (eN r₃).1 else (eN r₃).2) ((QNet 3).localIn t₁ 3) 0 *
           HQk.M 4 (fun i => if i.1.val = 1 then (eN r₄).1 else (eN r₄).2) ((QNet 3).localIn t₁ 4) 0)) =
        ∑ r₃, ∑ r₄,
          (A_mm (c2, b2) r₂ * B_mm (b3, e3) r₃ * C_mm (e4, c4) r₄) *
          (if (x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩) ∧ r₂ = r₃ ∧ r₃ = r₄ then 1 else 0) := by
      intro r₂
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₄ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      -- Inner sum over t₁ is HQk.eq evaluated on output tuple y
      let y : ∀ v : Fin 5, (QNet 3).Out (q ^ k₁) v := fun v =>
        match v with
        | ⟨0, _⟩ => fun _ => embA (x 0 ⟨⟨0, by decide⟩, h00⟩)
        | ⟨1, _⟩ => fun _ => embA (x 1 ⟨⟨0, by decide⟩, h10⟩)
        | ⟨2, _⟩ => fun i => if i.1.val = 1 then (eN r₂).1 else (eN r₂).2
        | ⟨3, _⟩ => fun i => if i.1.val = 1 then (eN r₃).1 else (eN r₃).2
        | ⟨4, _⟩ => fun i => if i.1.val = 1 then (eN r₄).1 else (eN r₄).2
      have hHQ := HQk.eq y
      simp only [Fin.sum_univ_one] at hHQ
      have hprod_y : ∀ t₁,
          (∏ v : Fin 5, HQk.M v (y v) ((QNet 3).localIn t₁ v) 0) =
          HQk.M 0 (fun _ => embA (x 0 ⟨⟨0, by decide⟩, h00⟩)) ((QNet 3).localIn t₁ 0) 0 *
          HQk.M 1 (fun _ => embA (x 1 ⟨⟨0, by decide⟩, h10⟩)) ((QNet 3).localIn t₁ 1) 0 *
          HQk.M 2 (fun i => if i.1.val = 1 then (eN r₂).1 else (eN r₂).2) ((QNet 3).localIn t₁ 2) 0 *
          HQk.M 3 (fun i => if i.1.val = 1 then (eN r₃).1 else (eN r₃).2) ((QNet 3).localIn t₁ 3) 0 *
          HQk.M 4 (fun i => if i.1.val = 1 then (eN r₄).1 else (eN r₄).2) ((QNet 3).localIn t₁ 4) 0 := fun t₁ => by
        rw [Fin.prod_univ_five]; rfl
      simp_rw [← hprod_y, ← hHQ]
      congr 1; apply propext
      constructor
      · rintro ⟨μ, hμ⟩
        have ha : embA (x 0 ⟨⟨0, by decide⟩, h00⟩) = embA (x 1 ⟨⟨0, by decide⟩, h10⟩) :=
          (hμ 0 ⟨0, by decide⟩).trans (hμ 1 ⟨0, by decide⟩).symm
        have ha' : x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩ :=
          Fin.ext (by simpa [embA] using congrArg Fin.val ha)
        have h23_1 : (eN r₂).1 = (eN r₃).1 := (hμ 2 ⟨1, by decide⟩).trans (hμ 3 ⟨1, by decide⟩).symm
        have h23_2 : (eN r₂).2 = (eN r₃).2 := (hμ 2 ⟨2, by decide⟩).trans (hμ 3 ⟨2, by decide⟩).symm
        have h34_1 : (eN r₃).1 = (eN r₄).1 := (hμ 3 ⟨1, by decide⟩).trans (hμ 4 ⟨1, by decide⟩).symm
        have h34_2 : (eN r₃).2 = (eN r₄).2 := (hμ 3 ⟨2, by decide⟩).trans (hμ 4 ⟨2, by decide⟩).symm
        exact ⟨ha', eN.injective (Prod.ext h23_1 h23_2), eN.injective (Prod.ext h34_1 h34_2)⟩
      · rintro ⟨ha, rfl, rfl⟩
        refine ⟨fun i => match i with | ⟨0, _⟩ => embA (x 0 ⟨0, by decide⟩) | ⟨1, _⟩ => (eN r₂).1 | ⟨2, _⟩ => (eN r₂).2,
          fun v ⟨i, hi⟩ => ?_⟩
        fin_cases v <;> fin_cases i <;> (try (simp [QNet] at hi; done)) <;>
          (simp [y]; try exact congrArg embA ha.symm)
    simp_rw [hswap]
    by_cases hA : x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩
    · simp only [hA, true_and]
      have hcoll : ∀ r₂ : Fin (q ^ (2 * k₁)),
          (∑ r₃, ∑ r₄, (A_mm (c2, b2) r₂ * B_mm (b3, e3) r₃ * C_mm (e4, c4) r₄) *
            (if r₂ = r₃ ∧ r₃ = r₄ then (1 : F) else 0)) =
          A_mm (c2, b2) r₂ * B_mm (b3, e3) r₂ * C_mm (e4, c4) r₂ := fun r₂ => by
        rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single r₂]
          · simp
          · intro r₄ _ hne; simp [hne.symm]
          · intro h; exact absurd (mem_univ _) h
        · intro r₃ _ hne; exact Finset.sum_eq_zero fun r₄ _ => by simp [hne.symm]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hcoll]
      rw [hMM_eq c2 b2 b3 e3 e4 c4]
      congr 1; apply propext; tauto
    · simp only [hA, false_and, ite_false, mul_zero, Finset.sum_const_zero]
  -- Assemble K23.Signed F q_fin (D^(k₁ + 2*k₂)) 1
  have hQtoK : ∀ {v : Fin 5} (e : (QNet 3).Inc v), K23.src e.1 = v ∨ K23.dst e.1 = v := by
    intro v ⟨e, he⟩; revert he; fin_cases e <;> fin_cases v <;> simp [QNet, K23, k2mSrc, k2mDst]
  refine ⟨{
    M := fun v x τ _ =>
      MQ_comp v x (fun e => (eWire (τ ⟨e.1, hQtoK e⟩)).1) *
      HPk.M v (toPairOut v x) (fun e => (eWire (τ ⟨e.1, e.2⟩)).2) 0
    eq := fun x => by
      simp only [Fin.sum_univ_one]
      let eT : (Fin 6 → Fin (D ^ (k₁ + 2 * k₂))) ≃ (Fin 6 → Fin (D ^ k₁)) × (Fin 6 → Fin (D ^ (2 * k₂))) :=
        (Equiv.arrowCongr (Equiv.refl _) eWire).trans (Equiv.arrowProdEquivProdArrow _ _ _)
      symm
      rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [Finset.prod_mul_distrib]
      have harg : ∀ t₁ t₂,
          (∏ v : Fin 5, MQ_comp v (x v) (fun e => (eWire (K23.localIn (eT.symm (t₁, t₂)) v ⟨e.1, hQtoK e⟩)).1)) *
          (∏ v : Fin 5, HPk.M v (toPairOut v (x v)) (fun e => (eWire (K23.localIn (eT.symm (t₁, t₂)) v ⟨e.1, e.2⟩)).2) 0) =
          (∏ v : Fin 5, MQ_comp v (x v) ((QNet 3).localIn t₁ v)) *
          (∏ v : Fin 5, HPk.M v (toPairOut v (x v)) (PairwiseNet.localIn t₂ v) 0) := fun t₁ t₂ => by
        congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;> (congr 1; funext e; dsimp [eT, Net.localIn]; simp)
      simp_rw [harg, ← Finset.mul_sum, ← Finset.sum_mul, hMQ_eq x]
      classical
      have hP : (if PairwiseNet.Consistent (D ^ (2 * k₂)) (fun v => toPairOut v (x v)) then (1 : F) else 0) =
          ∑ t₂ : Fin 6 → Fin (D ^ (2 * k₂)), ∏ v : Fin 5, HPk.M v (toPairOut v (x v)) (PairwiseNet.localIn t₂ v) 0 := by
        simpa [Fin.sum_univ_one] using HPk.eq (fun v => toPairOut v (x v))
      rw [← hP]
      have hcons_iff : K23.Consistent q_fin x ↔
          ((x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩) ∧
           ((eMid (embP (x 2 ⟨⟨1, by decide⟩, h21⟩))).1 = (eMid (embP (x 3 ⟨⟨1, by decide⟩, h31⟩))).1) ∧
           ((eMid (embP (x 2 ⟨⟨2, by decide⟩, h22⟩))).1 = (eMid (embP (x 4 ⟨⟨2, by decide⟩, h42⟩))).1) ∧
           ((eMid (embP (x 3 ⟨⟨3, by decide⟩, h33⟩))).1 = (eMid (embP (x 4 ⟨⟨3, by decide⟩, h43⟩))).1)) ∧
          PairwiseNet.Consistent (D ^ (2 * k₂)) (fun v => toPairOut v (x v)) := by
        constructor
        · rintro ⟨μ, hμ⟩
          refine ⟨⟨(hμ 0 ⟨⟨0, by decide⟩, h00⟩).trans (hμ 1 ⟨⟨0, by decide⟩, h10⟩).symm,
                   by rw [hμ 2 ⟨⟨1, by decide⟩, h21⟩, hμ 3 ⟨⟨1, by decide⟩, h31⟩],
                   by rw [hμ 2 ⟨⟨2, by decide⟩, h22⟩, hμ 4 ⟨⟨2, by decide⟩, h42⟩],
                   by rw [hμ 3 ⟨⟨3, by decide⟩, h33⟩, hμ 4 ⟨⟨3, by decide⟩, h43⟩]⟩,
                  ⟨fun i => match i with
                    | ⟨0, _⟩ => (eMid (embP (μ 1))).2
                    | ⟨1, _⟩ => (eMid (embP (μ 2))).2
                    | ⟨2, _⟩ => (eMid (embP (μ 3))).2,
                   fun v ⟨i, hi⟩ => ?_⟩⟩
          fin_cases v <;> fin_cases i <;>
            (try (simp [PairwiseNet] at hi; done)) <;>
            (dsimp [toPairOut]; congr 3; exact hμ _ _)
        · rintro ⟨⟨hA, hB1, hC1, hE1⟩, ⟨μp, hμp⟩⟩
          have hB2 : (eMid (embP (x 2 ⟨⟨1, by decide⟩, h21⟩))).2 = (eMid (embP (x 3 ⟨⟨1, by decide⟩, h31⟩))).2 :=
            (hμp 2 ⟨0, by decide⟩).trans (hμp 3 ⟨0, by decide⟩).symm
          have hC2 : (eMid (embP (x 2 ⟨⟨2, by decide⟩, h22⟩))).2 = (eMid (embP (x 4 ⟨⟨2, by decide⟩, h42⟩))).2 :=
            (hμp 2 ⟨1, by decide⟩).trans (hμp 4 ⟨1, by decide⟩).symm
          have hE2 : (eMid (embP (x 3 ⟨⟨3, by decide⟩, h33⟩))).2 = (eMid (embP (x 4 ⟨⟨3, by decide⟩, h43⟩))).2 :=
            (hμp 3 ⟨2, by decide⟩).trans (hμp 4 ⟨2, by decide⟩).symm
          have hB : x 2 ⟨⟨1, by decide⟩, h21⟩ = x 3 ⟨⟨1, by decide⟩, h31⟩ :=
            Fin.ext (by simpa [embP] using congrArg Fin.val (eMid.injective (Prod.ext hB1 hB2)))
          have hC : x 2 ⟨⟨2, by decide⟩, h22⟩ = x 4 ⟨⟨2, by decide⟩, h42⟩ :=
            Fin.ext (by simpa [embP] using congrArg Fin.val (eMid.injective (Prod.ext hC1 hC2)))
          have hE : x 3 ⟨⟨3, by decide⟩, h33⟩ = x 4 ⟨⟨3, by decide⟩, h43⟩ :=
            Fin.ext (by simpa [embP] using congrArg Fin.val (eMid.injective (Prod.ext hE1 hE2)))
          refine ⟨fun i => match i with
            | ⟨0, _⟩ => x 0 ⟨⟨0, by decide⟩, h00⟩
            | ⟨1, _⟩ => x 2 ⟨⟨1, by decide⟩, h21⟩
            | ⟨2, _⟩ => x 2 ⟨⟨2, by decide⟩, h22⟩
            | ⟨3, _⟩ => x 3 ⟨⟨3, by decide⟩, h33⟩,
            fun v ⟨i, hi⟩ => ?_⟩
          fin_cases v <;> fin_cases i <;> (try (simp [K23] at hi; done)) <;>
            (dsimp only; first | rfl | exact hA.symm | exact hB.symm | exact hC.symm | exact hE.symm)
      by_cases h1 : (x 0 ⟨⟨0, by decide⟩, h00⟩ = x 1 ⟨⟨0, by decide⟩, h10⟩) ∧
           ((eMid (embP (x 2 ⟨⟨1, by decide⟩, h21⟩))).1 = (eMid (embP (x 3 ⟨⟨1, by decide⟩, h31⟩))).1) ∧
           ((eMid (embP (x 2 ⟨⟨2, by decide⟩, h22⟩))).1 = (eMid (embP (x 4 ⟨⟨2, by decide⟩, h42⟩))).1) ∧
           ((eMid (embP (x 3 ⟨⟨3, by decide⟩, h33⟩))).1 = (eMid (embP (x 4 ⟨⟨3, by decide⟩, h43⟩))).1)
      · by_cases h2 : PairwiseNet.Consistent (D ^ (2 * k₂)) (fun v => toPairOut v (x v))
        · rw [if_pos h1, if_pos h2, mul_one, if_pos (hcons_iff.2 ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun hc => h2 (hcons_iff.1 hc).2)]
      · rw [if_neg h1, zero_mul, if_neg (fun hc => h1 (hcons_iff.1 hc).1)] }⟩

set_option maxHeartbeats 400000 in
/-- **Proposition 7 (Signed rate for `E₀₁ ⊗ K₃` via matrix multiplication).**
Over every field `F`, if `ω` is an achievable matrix multiplication exponent over `F`, then
every rate below `ω / (2 * (ω - 1))` is signed-achievable for `E₀₁ ⊗ K₃` on `K_{2,3}` with `r = 1`. -/
theorem prop_signed_k23 (F : Type*) [Field F] (ω : ℝ) (hω : IsMatMulExponent F ω) :
    K23.SignedAchievable F (ω / (2 * (ω - 1))) := by
  intro ε hε
  obtain ⟨hω2, hMM_exp⟩ := hω
  let α : ℝ := ω / (2 * (ω - 1))
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by linarith)]; linarith
  by_cases hεα : α ≤ ε
  · obtain ⟨q, D, r, hD2, hr1, ⟨HQ⟩, _, _⟩ := thm_signed_qm F 3 le_rfl (1 / 2) (by norm_num)
    -- Wait: thm_signed_qm gives r = 1 directly via qnet_signed_block!
    obtain ⟨q₀, r_cat, hq₀, hr1', _, ⟨HQ0⟩⟩ := qnet_signed_block F 3 1 1 le_rfl le_rfl
    have hD0_2 : 2 ≤ ((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat := by
      have : 2 ≤ (3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1 := by omega
      exact le_trans this (Nat.le_mul_of_pos_right _ hr1')
    have hMM1 : MatMulRankLe F 1 (q₀ ^ (2 * 1)) := by
      have hq1 : 1 ≤ q₀ := by
        by_contra h0; push_neg at h0; have : q₀ = 0 := by omega
        rw [this, zero_mul] at hq₀; simp at hq₀
      have hN1 : 0 < q₀ ^ (2 * 1) := pow_pos (by omega) _
      refine ⟨fun _ r => if r.val = 0 then 1 else 0, fun _ r => if r.val = 0 then 1 else 0,
              fun _ r => if r.val = 0 then 1 else 0, fun i₁ j₁ i₂ j₂ i₃ j₃ => ?_⟩
      rw [Finset.sum_eq_single (⟨0, hN1⟩ : Fin (q₀ ^ (2 * 1)))]
      · simp [Subsingleton.elim j₁ i₂, Subsingleton.elim j₂ i₃, Subsingleton.elim j₃ i₁]
      · intro r _ hne; have : r.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (mem_univ _) h
    obtain ⟨HK⟩ := k23_signed_block (k₁ := 1) (k₂ := 0) HQ0 hMM1
    refine ⟨_, _, 1, by simpa using hD0_2, le_rfl, ⟨HK⟩, ?_, ?_⟩
    · have hq1 : 1 ≤ min (q₀ ^ 1) (1 * (((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat) ^ (2 * 0)) := by
        have : 1 ≤ q₀ := by
          by_contra h0; push_neg at h0; have : q₀ = 0 := by omega
          rw [this, zero_mul] at hq₀; simp at hq₀
        simp [this]
      have hD0_1 : 1 ≤ (((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat) ^ (1 + 2 * 0) := by
        simpa using le_trans (by omega : 1 ≤ 2) hD0_2
      have hlogq : 0 ≤ log2 ((min (q₀ ^ 1) (1 * (((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat) ^ (2 * 0)) : ℕ) : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hq1)) (Real.log_nonneg one_le_two)
      have hlogD : 0 ≤ log2 ((((((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat) ^ (1 + 2 * 0) : ℕ) : ℝ)) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hD0_1)) (Real.log_nonneg one_le_two)
      have hα_le_ε : ω / (2 * (ω - 1)) - ε ≤ 0 := by dsimp [α] at hεα; linarith
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hα_le_ε hlogD) hlogq
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      have hD0_1 : 1 ≤ (((3 * 3 - 2) * ((3 - 1) * 1 + 1) ^ 1 + 1) * r_cat) ^ (1 + 2 * 0) := by
        simpa using le_trans (by omega : 1 ≤ 2) hD0_2
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast hD0_1)) (Real.log_nonneg one_le_two))
  · push_neg at hεα
    -- Choose δ > 0 small so α * (1 - δ) / (1 + δ) ≥ α - ε / 4
    let δ : ℝ := min (1 / 2) (ε / (8 * ω))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / (8 * ω) := min_le_right _ _
    obtain ⟨q, D, hD2, ⟨HQ⟩, hqD⟩ := qnet_signed_rate_r1 F 3 le_rfl δ hδ
    obtain ⟨n₀, hn₀⟩ := hMM_exp δ hδ
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    have hlogq_pos : 0 < Real.log (q : ℝ) := by nlinarith
    have hq2 : 2 ≤ q := by
      by_contra hlt; push_neg at hlt
      have : (q : ℝ) ≤ 1 := by exact_mod_cast (by omega : q ≤ 1)
      have hle : Real.log (q : ℝ) ≤ 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le q) with h0 | hpos
        · rw [← h0]; simp
        · exact Real.log_nonpos (by positivity) this
      linarith
    -- Pick large M so k₁ = ⌈2 * M * α⌉₊, k₂ = ⌈M * (1 - α)⌉₊ gives n = ⌊(q^(2*k₁))^(1/(ω+δ))⌋₊ ≥ max n₀ 2
    -- and k₁ / (k₁ + 2 * k₂) ≈ α, and log(n) / log(D^(k₁+2*k₂)) ≈ 2*α*(1-δ)/(ω+δ).
    let M : ℕ := max (max n₀ 2) (⌈(16 / ε) + 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ)⌉₊ + 1)
    let k₁ : ℕ := ⌈2 * (M : ℝ) * α⌉₊
    let k₂ : ℕ := ⌈(M : ℝ) * (1 - α)⌉₊
    have hk₁_ge : 2 * (M : ℝ) * α ≤ (k₁ : ℝ) := Nat.le_ceil _
    have hk₁_le : (k₁ : ℝ) ≤ 2 * (M : ℝ) * α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hk₂_ge : (M : ℝ) * (1 - α) ≤ (k₂ : ℝ) := Nat.le_ceil _
    have hk₂_le : (k₂ : ℝ) ≤ (M : ℝ) * (1 - α) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have hM_ge : (16 / ε) + 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ) ≤ (M : ℝ) := by
      have h1 : (⌈(16 / ε) + 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ)⌉₊ : ℝ) ≤ (M : ℝ) := by
        have : ⌈(16 / ε) + 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ)⌉₊ ≤ M :=
          le_trans (Nat.le_succ _) (le_max_right _ _)
        exact_mod_cast this
      exact (Nat.le_ceil _).trans h1
    have hM_pos : (0 : ℝ) < M := by
      have : 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      exact_mod_cast (by omega : 0 < M)
    let N : ℕ := q ^ (2 * k₁)
    let n : ℕ := ⌊(N : ℝ) ^ (1 / (ω + δ))⌋₊
    -- Show n ≥ max n₀ 2
    have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
    have hωδ_pos : 0 < ω + δ := by linarith
    have hn_ge_max : max n₀ 2 ≤ n := by
      refine Nat.le_floor ?_
      have hlog_target : Real.log ((max n₀ 2 : ℕ) : ℝ) ≤ (1 / (ω + δ)) * Real.log (N : ℝ) := by
        have h1 : Real.log (N : ℝ) = (2 * (k₁ : ℝ)) * Real.log (q : ℝ) := by
          dsimp [N]; push_cast; rw [Real.log_pow]; push_cast; ring
        rw [h1]
        have h2 : 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) ≤ (M : ℝ) * Real.log (q : ℝ) := by
          have h3 : 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ) ≤ (M : ℝ) := by
            have h16 : (0 : ℝ) ≤ 16 / ε := by positivity
            linarith
          exact (div_le_iff₀ hlogq_pos).1 h3
        have hα_half : (1 / 2 : ℝ) ≤ α := by
          dsimp [α]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        have hk1_M : (M : ℝ) ≤ (k₁ : ℝ) := by nlinarith
        rw [one_div_mul_eq_div, le_div_iff₀ hωδ_pos]
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ ((max n₀ 2 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ max n₀ 2))]
      rw [← Real.exp_log (show (0 : ℝ) < ((max n₀ 2 : ℕ) : ℝ) by positivity),
          Real.rpow_def_of_pos hN_pos]
      exact Real.exp_le_exp.2 (by linarith)
    have hn_ge : n₀ ≤ n := le_trans (le_max_left _ _) hn_ge_max
    have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) hn_ge_max
    -- Show ⌊n^(ω+δ)⌋₊ ≤ N so MatMulRankLe F n N holds!
    have hMM_n : MatMulRankLe F n ⌊(n : ℝ) ^ (ω + δ)⌋₊ := hn₀ n hn_ge
    have hrank_le : ⌊(n : ℝ) ^ (ω + δ)⌋₊ ≤ N := by
      refine Nat.floor_le_of_le ?_
      have hn_le : (n : ℝ) ≤ (N : ℝ) ^ (1 / (ω + δ)) := Nat.floor_le (by positivity)
      calc (n : ℝ) ^ (ω + δ) ≤ ((N : ℝ) ^ (1 / (ω + δ))) ^ (ω + δ) :=
            Real.rpow_le_rpow (by positivity) hn_le hωδ_pos.le
        _ = (N : ℝ) ^ ((1 / (ω + δ)) * (ω + δ)) := (Real.rpow_mul hN_pos.le _ _).symm
        _ = (N : ℝ) := by rw [one_div_mul_cancel hωδ_pos.ne', Real.rpow_one]
    have hMM_N : MatMulRankLe F n N := by
      obtain ⟨A, B, C, hABC⟩ := hMM_n
      let N' := ⌊(n : ℝ) ^ (ω + δ)⌋₊
      refine ⟨fun p r => if h : r.val < N' then A p ⟨r.val, h⟩ else 0,
              fun p r => if h : r.val < N' then B p ⟨r.val, h⟩ else 0,
              fun p r => if h : r.val < N' then C p ⟨r.val, h⟩ else 0,
              fun i₁ j₁ i₂ j₂ i₃ j₃ => ?_⟩
      rw [← hABC i₁ j₁ i₂ j₂ i₃ j₃]
      -- Sum over r : Fin N with r.val < N' equals sum over r' : Fin N'
      rw [← Finset.sum_subset (subset_univ (univ.filter fun r : Fin N => r.val < N'))]
      · refine Finset.sum_bij (fun r hr => (⟨r.val, (mem_filter.1 hr).2⟩ : Fin N')) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro r' _; exact ⟨⟨r'.val, lt_of_lt_of_le r'.isLt hrank_le⟩, mem_filter.2 ⟨mem_univ _, r'.isLt⟩, Fin.ext rfl⟩
        · intro r hr; have hlt := (mem_filter.1 hr).2; simp [hlt]
      · intro r _ hr; simp only [mem_filter, mem_univ, true_and] at hr; simp [hr]
    obtain ⟨HK⟩ := k23_signed_block (k₁ := k₁) (k₂ := k₂) HQ hMM_N
    have hD_pow2 : 2 ≤ D ^ (k₁ + 2 * k₂) := by
      have hk1_pos : 1 ≤ k₁ := by
        have : (0 : ℝ) < 2 * (M : ℝ) * α := by positivity
        exact Nat.ceil_pos.2 this
      exact le_trans hD2 (Nat.le_self_pow (by omega) _)
    refine ⟨min (q ^ k₁) (n * D ^ (2 * k₂)), D ^ (k₁ + 2 * k₂), 1, hD_pow2, le_rfl, ⟨HK⟩, ?_, ?_⟩
    · -- Prove (α - ε) * log(D^(k₁ + 2*k₂)) ≤ log(min(q^k₁, n * D^(2*k₂)))
      have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      unfold log2
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hlog2pos.le
      have hden_le : (k₁ : ℝ) + 2 * (k₂ : ℝ) ≤ 2 * (M : ℝ) + 3 := by linarith
      have hlogD_tot : Real.log (((D ^ (k₁ + 2 * k₂) : ℕ) : ℝ)) = ((k₁ : ℝ) + 2 * (k₂ : ℝ)) * Real.log (D : ℝ) := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      rw [hlogD_tot]
      -- Lower bound both branches of min(q^k₁, n * D^(2*k₂))
      have hbranch1 : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) * Real.log (D : ℝ) ≤ Real.log ((q ^ k₁ : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow]
        have h1 : (k₁ : ℝ) * ((1 - δ) * Real.log (D : ℝ)) ≤ (k₁ : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hqD (by positivity)
        have h2 : (α - ε) * (2 * (M : ℝ) + 3) ≤ 2 * (M : ℝ) * α * (1 - δ) := by
          have hM16 : 16 / ε ≤ (M : ℝ) := by
            have : (0 : ℝ) ≤ 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ) :=
              div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max n₀ 2)))) hlogq_pos.le
            linarith
          have hεM : 16 ≤ ε * (M : ℝ) := by have := (div_le_iff₀ hε).1 hM16; linarith
          have hαδ : α * δ ≤ ε / 4 := by
            have h1' : δ * (8 * ω) ≤ ε := (le_div_iff₀ (by linarith)).1 hδ_ε
            have h2' : α * δ ≤ δ := by nlinarith [hα_le1, hδ]
            nlinarith [hω2, h1', h2']
          nlinarith
        have h3 : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) ≤ (k₁ : ℝ) * (1 - δ) := by
          have h1me : 0 ≤ α - ε := by linarith
          have : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) ≤ (α - ε) * (2 * (M : ℝ) + 3) :=
            mul_le_mul_of_nonneg_left hden_le h1me
          nlinarith
        nlinarith
      have hbranch2 : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) * Real.log (D : ℝ) ≤
          Real.log (((n * D ^ (2 * k₂) : ℕ) : ℝ)) := by
        have hlogn : (2 * (k₁ : ℝ) * (1 - δ) / (ω + δ)) * Real.log (D : ℝ) - Real.log 2 ≤ Real.log (n : ℝ) := by
          -- n + 1 > N^(1/(ω+δ)), and n ≥ 2 => n ≥ (1/2) * (n + 1) ≥ (1/2) * N^(1/(ω+δ))
          have h1 : (N : ℝ) ^ (1 / (ω + δ)) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
          have h3 : (N : ℝ) ^ (1 / (ω + δ)) ≤ 2 * (n : ℝ) := by linarith
          have h4 := Real.log_le_log (by positivity) h3
          rw [Real.log_rpow hN_pos, Real.log_mul (by norm_num) (by positivity)] at h4
          have hlogN : Real.log (N : ℝ) = (2 * (k₁ : ℝ)) * Real.log (q : ℝ) := by
            dsimp [N]; push_cast; rw [Real.log_pow]; push_cast; ring
          rw [hlogN] at h4
          have h5 : (2 * (k₁ : ℝ)) * ((1 - δ) * Real.log (D : ℝ)) ≤ (2 * (k₁ : ℝ)) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_left hqD (by positivity)
          have h6 : (2 * (k₁ : ℝ) * (1 - δ) / (ω + δ)) * Real.log (D : ℝ) ≤
              (1 / (ω + δ)) * ((2 * (k₁ : ℝ)) * Real.log (q : ℝ)) := by
            rw [one_div_mul_eq_div, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith) hωδ_pos.le
          linarith
        have hlogprod : Real.log (((n * D ^ (2 * k₂) : ℕ) : ℝ)) =
            Real.log (n : ℝ) + (2 * (k₂ : ℝ)) * Real.log (D : ℝ) := by
          push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        rw [hlogprod]
        -- Key identity: 2 * α / ω + (1 - α) = α!
        have hα_id : 2 * α / ω + (1 - α) = α := by
          dsimp [α]; have hω0 : ω ≠ 0 := by linarith
          have hω1 : ω - 1 ≠ 0 := by linarith
          field_simp [hω0, hω1]; ring
        -- Compare 2 * k₁ * (1 - δ) / (ω + δ) + 2 * k₂ against (α - ε) * (2M + 3) + 1
        have hM16 : 16 / ε ≤ (M : ℝ) := by
          have : (0 : ℝ) ≤ 4 * (ω + 1) * Real.log ((max n₀ 2 : ℕ) : ℝ) / Real.log (q : ℝ) :=
            div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max n₀ 2)))) hlogq_pos.le
          linarith
        have hεM : 16 ≤ ε * (M : ℝ) := by have := (div_le_iff₀ hε).1 hM16; linarith
        have hratio : 2 * α / ω - ε / 4 ≤ 2 * α * (1 - δ) / (ω + δ) := by
          have h1 : 2 * α / ω - 2 * α * (1 - δ) / (ω + δ) = 2 * α * δ * (ω + 1) / (ω * (ω + δ)) := by
            have hω0 : ω ≠ 0 := by linarith
            field_simp [hω0, hωδ_pos.ne']; ring
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', h1]
          rw [div_le_iff₀ (mul_pos (by linarith) hωδ_pos)]
          have hδω : δ * (8 * ω) ≤ ε := (le_div_iff₀ (by linarith)).1 hδ_ε
          have h2a : 2 * α * δ * (ω + 1) ≤ 4 * (δ * ω) := by
            have hω1 : ω + 1 ≤ 2 * ω := by linarith
            have hαδ : 0 ≤ 2 * α * δ := by positivity
            have hstep1 : 2 * α * δ * (ω + 1) ≤ 2 * α * δ * (2 * ω) := mul_le_mul_of_nonneg_left hω1 hαδ
            have hstep2 : 2 * α * δ * (2 * ω) ≤ 2 * 1 * δ * (2 * ω) := by nlinarith [hα_le1, hδ, hω2]
            linarith
          have hωprod : 2 ≤ ω * (ω + δ) := by nlinarith [hω2, hδ]
          have hε2 : ε / 2 ≤ (ε / 4) * (ω * (ω + δ)) := by nlinarith [hε, hωprod]
          linarith
        have hlog2_le : Real.log 2 ≤ Real.log (D : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hD2)
        have hcoeff : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) + 1 ≤
            2 * (k₁ : ℝ) * (1 - δ) / (ω + δ) + 2 * (k₂ : ℝ) := by
          have h1me : 0 ≤ α - ε := by linarith
          have hA1 : (α - ε) * ((k₁ : ℝ) + 2 * (k₂ : ℝ)) ≤ (α - ε) * (2 * (M : ℝ) + 3) :=
            mul_le_mul_of_nonneg_left hden_le h1me
          have hA2 : 2 * (M : ℝ) * (2 * α * (1 - δ) / (ω + δ)) ≤ 2 * (k₁ : ℝ) * (1 - δ) / (ω + δ) := by
            have h1d : 0 ≤ 1 - δ := by linarith
            have htmp : 2 * (M : ℝ) * (2 * α) ≤ 2 * (k₁ : ℝ) := by linarith
            have htmp2 : 2 * (M : ℝ) * (2 * α * (1 - δ)) ≤ 2 * (k₁ : ℝ) * (1 - δ) := by
              have := mul_le_mul_of_nonneg_right htmp h1d; linarith
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right htmp2 hωδ_pos.le
          have hA3 : 2 * (M : ℝ) * (1 - α) ≤ 2 * (k₂ : ℝ) := by linarith
          have hA4 : 2 * (M : ℝ) * (α - ε / 4) ≤
              2 * (M : ℝ) * (2 * α * (1 - δ) / (ω + δ)) + 2 * (M : ℝ) * (1 - α) := by
            have hsum : α - ε / 4 ≤ 2 * α * (1 - δ) / (ω + δ) + (1 - α) := by linarith
            have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity)
            linarith
          have hA5 : (α - ε) * (2 * (M : ℝ) + 3) + 1 ≤ 2 * (M : ℝ) * (α - ε / 4) := by
            have : (α - ε) * (2 * (M : ℝ) + 3) + 1 - 2 * (M : ℝ) * (α - ε / 4) =
                3 * α - 3 * ε + 1 - (3 / 2) * (ε * (M : ℝ)) := by ring
            linarith [hα_le1, hε, hεM]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff hlogD_pos.le
        linarith
      rcases le_total (q ^ k₁) (n * D ^ (2 * k₂)) with hle | hle
      · rw [min_eq_left hle]; dsimp only [α] at hbranch1; linarith [hbranch1]
      · rw [min_eq_right hle]; dsimp only [α] at hbranch2; linarith [hbranch2]
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D ^ (k₁ + 2 * k₂))))
        (Real.log_nonneg one_le_two))

end SignedK23

end InfoTheory.PaperProofs.HeraldedNetworkCoding.SignedRates
