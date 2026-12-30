import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Characteristic Elementary-Abelian Normal Series and Non-Abelian Conjugation Cancellation

Formalizes Steps 2 and 3 of Theorem 1 (`thm:solvable-noisy`) of `mac-maximal-error-switching`:

* `ElemAbelianSeries G`: a normal series `G = G_0 ⊵ G_1 ⊵ ⋯ ⊵ G_ℓ = {1}` with `G_j ⊴ G`
  and each quotient `V_j = G_j / G_{j+1}` a finite elementary abelian `p_j`-group (hence a
  `ZMod p_j`-vector space via `Additive (V_j)`).
* `exists_elemAbelianSeries`: every finite solvable group admits an `ElemAbelianSeries G`.
* Transport along any surjective homomorphism `π : G →* H`:
  - `H_j := G_j.map π ⊴ H`,
  - surjective `ZMod p_j`-linear projection `L_j : Additive V_j →ₗ[ZMod p_j] Additive V_{H,j}`,
  - conjugation automorphism `Ad_j(h) : Additive V_{H,j} ≃ₗ[ZMod p_j] Additive V_{H,j}` for `h : H`.
* Set-theoretic sections `σ_j`, unique prefix/suffix decomposition `x = x_{<j} * x_{≥j}`, and the
  **non-abelian conjugation cancellation identity** (eqs. (3)–(4)):
  `w_j = (π x_{<j})⁻¹ * (π x * n) * n_{<j}⁻¹ ∈ H_j` and
  `q_{H,j} w_j = L_j(x_j) + Ad_j(n_{<j})(n_j)`.
* Linear-map uniformity lemma over `ZMod p`: for any nonzero `v : Fin k → ZMod p`, a uniform random
  tuple `b : Fin k → V` makes `∑ i, v i • b i` uniform on `V`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Elementary abelian `ZMod p`-module structure on finite abelian groups of exponent `p` -/

section ElemAbelianModule

/-- Given a commutative group `V` of prime exponent `p`, equip `Additive V` with a
    `ZMod p`-module structure. -/
noncomputable def zmodModuleOfExpPrime {V : Type*} [CommGroup V] (p : ℕ) [Fact (Nat.Prime p)]
    (hexp : ∀ a : V, a ^ p = 1) : Module (ZMod p) (Additive V) :=
  AddCommGroup.zmodModule (fun x : Additive V => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    rw [hexp])

/-- A group homomorphism between commutative groups of exponent `p` is `ZMod p`-linear on
    their `Additive` versions. -/
noncomputable def zmodLinearMapOfMonoidHom {V W : Type*} [CommGroup V] [CommGroup W]
    (p : ℕ) [Fact (Nat.Prime p)]
    (hV : ∀ a : V, a ^ p = 1) (hW : ∀ b : W, b ^ p = 1)
    (f : V →* W) :
    @LinearMap (ZMod p) (ZMod p) _ _ (RingHom.id (ZMod p))
      (Additive V) (Additive W) _ _ (zmodModuleOfExpPrime p hV) (zmodModuleOfExpPrime p hW) :=
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExpPrime p hV
  letI : Module (ZMod p) (Additive W) := zmodModuleOfExpPrime p hW
  { toFun := fun x => Additive.ofMul (f (Additive.toMul x))
    map_add' := fun x y => by
      change Additive.ofMul (f (Additive.toMul x * Additive.toMul y)) =
        Additive.ofMul (f (Additive.toMul x) * f (Additive.toMul y))
      rw [map_mul]
    map_smul' := fun r x => by
      change Additive.ofMul (f (Additive.toMul (r • x))) = r • Additive.ofMul (f (Additive.toMul x))
      have hnat : ∀ (n : ℕ), Additive.ofMul (f (Additive.toMul (n • x))) =
          n • Additive.ofMul (f (Additive.toMul x)) := by
        intro n
        change Additive.ofMul (f ((Additive.toMul x) ^ n)) =
          Additive.ofMul ((f (Additive.toMul x)) ^ n)
        rw [map_pow]
      have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
      rw [hr, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact hnat r.val }

end ElemAbelianModule

/-! ### 2. Normal series with elementary-abelian quotients -/

/-- A normal series `G = G_0 ⊵ G_1 ⊵ ⋯ ⊵ G_ℓ = ⊥` with each `G_j ⊴ G` and each factor
    `G_j / G_{j+1}` a finite elementary abelian `p_j`-group. -/
structure ElemAbelianSeries (G : Type*) [Group G] where
  len : ℕ
  sub : Fin (len + 1) → Subgroup G
  sub_zero : sub 0 = ⊤
  sub_last : sub (Fin.last len) = ⊥
  antitone : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc
  normal : ∀ j : Fin (len + 1), (sub j).Normal
  prime : Fin len → ℕ
  hp : ∀ j : Fin len, Nat.Prime (prime j)
  comm : ∀ j : Fin len, ∀ a b : sub j.castSucc, (a : G) * b * a⁻¹ * b⁻¹ ∈ sub j.succ
  exp : ∀ j : Fin len, ∀ a : sub j.castSucc, (a : G) ^ (prime j) ∈ sub j.succ

/-- An intermediate normal chain `K = H_0 ⊵ H_1 ⊵ ⋯ ⊵ H_ℓ = L` between two `G`-normal subgroups
    `L ≤ K`, with each `H_j ⊴ G` and elementary abelian factors. -/
private structure ElemAbelianChain {G : Type*} [Group G] (K L : Subgroup G) where
  len : ℕ
  sub : Fin (len + 1) → Subgroup G
  sub_zero : sub 0 = K
  sub_last : sub (Fin.last len) = L
  antitone : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc
  normal : ∀ j : Fin (len + 1), (sub j).Normal
  prime : Fin len → ℕ
  hp : ∀ j : Fin len, Nat.Prime (prime j)
  comm : ∀ j : Fin len, ∀ a b : sub j.castSucc, (a : G) * b * a⁻¹ * b⁻¹ ∈ sub j.succ
  exp : ∀ j : Fin len, ∀ a : sub j.castSucc, (a : G) ^ (prime j) ∈ sub j.succ

private def ElemAbelianChain.refl {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    ElemAbelianChain K K where
  len := 0
  sub := fun _ => K
  sub_zero := rfl
  sub_last := rfl
  antitone := fun j => Fin.elim0 j
  normal := fun _ => inferInstance
  prime := fun j => Fin.elim0 j
  hp := fun j => Fin.elim0 j
  comm := fun j => Fin.elim0 j
  exp := fun j => Fin.elim0 j

/-- Concatenate a chain from `K` to `M` with a chain from `M` to `L`. -/
private def ElemAbelianChain.trans {G : Type*} [Group G] {K M L : Subgroup G}
    (c₁ : ElemAbelianChain K M) (c₂ : ElemAbelianChain M L) : ElemAbelianChain K L where
  len := c₁.len + c₂.len
  sub := fun i =>
    if h : i.val ≤ c₁.len then c₁.sub ⟨i.val, Nat.lt_succ_of_le h⟩
    else c₂.sub ⟨i.val - c₁.len, by omega⟩
  sub_zero := by simp [c₁.sub_zero]
  sub_last := by
    by_cases h : c₂.len = 0
    · have h1 : c₁.len + c₂.len ≤ c₁.len := by omega
      simp only [Fin.val_last, h1, ↓reduceDIte]
      have heq : (⟨c₁.len + c₂.len, Nat.lt_succ_of_le h1⟩ : Fin (c₁.len + 1)) = Fin.last c₁.len :=
        Fin.ext (by simp [h])
      rw [heq, c₁.sub_last, ← c₂.sub_zero]
      have h0 : (0 : Fin (c₂.len + 1)) = Fin.last c₂.len := Fin.ext (by simp [h])
      rw [h0, c₂.sub_last]
    · have h1 : ¬ (c₁.len + c₂.len ≤ c₁.len) := by omega
      simp only [Fin.val_last, h1, ↓reduceDIte]
      have heq : (⟨c₁.len + c₂.len - c₁.len, by omega⟩ : Fin (c₂.len + 1)) = Fin.last c₂.len :=
        Fin.ext (by simp)
      rw [heq, c₂.sub_last]
  antitone := fun j => by
    have hjlt := j.isLt
    by_cases h1 : j.val + 1 ≤ c₁.len
    · have h0 : j.val ≤ c₁.len := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
      exact c₁.antitone ⟨j.val, by omega⟩
    · by_cases h0 : j.val ≤ c₁.len
      · have hj : j.val = c₁.len := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
        have heq1 : (⟨j.val, Nat.lt_succ_of_le h0⟩ : Fin (c₁.len + 1)) = Fin.last c₁.len :=
          Fin.ext hj
        have hsub1 : c₁.sub ⟨j.val, Nat.lt_succ_of_le h0⟩ = c₂.sub 0 := by
          rw [heq1, c₁.sub_last, c₂.sub_zero]
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨0, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        rw [hsub1, heq2]
        exact c₂.antitone ⟨0, by omega⟩
      · simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
        have heq1 : (⟨j.val - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨j.val - c₁.len, by omega⟩ : Fin c₂.len).castSucc := rfl
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨j.val - c₁.len, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        rw [heq1, heq2]
        exact c₂.antitone ⟨j.val - c₁.len, by omega⟩
  normal := fun i => by
    split_ifs
    · exact c₁.normal _
    · exact c₂.normal _
  prime := fun j =>
    if h : j.val < c₁.len then c₁.prime ⟨j.val, h⟩
    else c₂.prime ⟨j.val - c₁.len, by have := j.isLt; omega⟩
  hp := fun j => by
    split_ifs
    · exact c₁.hp _
    · exact c₂.hp _
  comm := fun j a b => by
    have hjlt := j.isLt
    have ha0 := a.2
    have hb0 := b.2
    by_cases h : j.val < c₁.len
    · have h0 : j.val ≤ c₁.len := by omega
      have h1 : j.val + 1 ≤ c₁.len := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte] at ha0 hb0 ⊢
      exact c₁.comm ⟨j.val, h⟩ ⟨a.1, ha0⟩ ⟨b.1, hb0⟩
    · by_cases h0 : j.val = c₁.len
      · have hle : j.val ≤ c₁.len := by omega
        have hgt : ¬ (j.val + 1 ≤ c₁.len) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hle, hgt, ↓reduceDIte] at ha0 hb0 ⊢
        have heq1 : (⟨j.val, Nat.lt_succ_of_le hle⟩ : Fin (c₁.len + 1)) = Fin.last c₁.len :=
          Fin.ext h0
        have hsub : c₁.sub ⟨j.val, Nat.lt_succ_of_le hle⟩ = c₂.sub 0 := by
          rw [heq1, c₁.sub_last, c₂.sub_zero]
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨0, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        have ha : (a : G) ∈ c₂.sub (⟨0, by omega⟩ : Fin c₂.len).castSucc := hsub ▸ ha0
        have hb : (b : G) ∈ c₂.sub (⟨0, by omega⟩ : Fin c₂.len).castSucc := hsub ▸ hb0
        rw [heq2]
        exact c₂.comm ⟨0, by omega⟩ ⟨a.1, ha⟩ ⟨b.1, hb⟩
      · have hle : ¬ (j.val ≤ c₁.len) := by omega
        have hgt : ¬ (j.val + 1 ≤ c₁.len) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hle, hgt, ↓reduceDIte] at ha0 hb0 ⊢
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨j.val - c₁.len, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        rw [heq2]
        exact c₂.comm ⟨j.val - c₁.len, by omega⟩ ⟨a.1, ha0⟩ ⟨b.1, hb0⟩
  exp := fun j a => by
    have hjlt := j.isLt
    have ha0 := a.2
    by_cases h : j.val < c₁.len
    · have h0 : j.val ≤ c₁.len := by omega
      have h1 : j.val + 1 ≤ c₁.len := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h, h0, h1, ↓reduceDIte] at ha0 ⊢
      exact c₁.exp ⟨j.val, h⟩ ⟨a.1, ha0⟩
    · by_cases h0 : j.val = c₁.len
      · have hle : j.val ≤ c₁.len := by omega
        have hgt : ¬ (j.val + 1 ≤ c₁.len) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h, hle, hgt, ↓reduceDIte] at ha0 ⊢
        have heq1 : (⟨j.val, Nat.lt_succ_of_le hle⟩ : Fin (c₁.len + 1)) = Fin.last c₁.len :=
          Fin.ext h0
        have hsub : c₁.sub ⟨j.val, Nat.lt_succ_of_le hle⟩ = c₂.sub 0 := by
          rw [heq1, c₁.sub_last, c₂.sub_zero]
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨0, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        have heq3 : (⟨j.val - c₁.len, by omega⟩ : Fin c₂.len) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        have ha : (a : G) ∈ c₂.sub (⟨0, by omega⟩ : Fin c₂.len).castSucc := hsub ▸ ha0
        rw [heq2, heq3]
        exact c₂.exp ⟨0, by omega⟩ ⟨a.1, ha⟩
      · have hle : ¬ (j.val ≤ c₁.len) := by omega
        have hgt : ¬ (j.val + 1 ≤ c₁.len) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h, hle, hgt, ↓reduceDIte] at ha0 ⊢
        have heq2 : (⟨j.val + 1 - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
            (⟨j.val - c₁.len, by omega⟩ : Fin c₂.len).succ := Fin.ext (by simp; omega)
        rw [heq2]
        exact c₂.exp ⟨j.val - c₁.len, by omega⟩ ⟨a.1, ha0⟩

/-- One-step elementary-abelian chain from `K` to `L` when `K / L` is abelian of prime exponent `p`. -/
private def ElemAbelianChain.single {G : Type*} [Group G] {K L : Subgroup G}
    [K.Normal] [L.Normal] (hLK : L ≤ K) (p : ℕ) (hp : Nat.Prime p)
    (hcomm : ∀ a b : K, (a : G) * b * a⁻¹ * b⁻¹ ∈ L)
    (hexp : ∀ a : K, (a : G) ^ p ∈ L) : ElemAbelianChain K L where
  len := 1
  sub := fun i => if i.val = 0 then K else L
  sub_zero := rfl
  sub_last := rfl
  antitone := fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj; exact hLK
  normal := fun i => by split_ifs <;> infer_instance
  prime := fun _ => p
  hp := fun _ => hp
  comm := fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj; exact hcomm
  exp := fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj; exact hexp

/-- Refine any `G`-normal abelian step `L ≤ K` in a finite group `G` into a `G`-normal
    elementary-abelian chain `K = H_0 ⊵ ⋯ ⊵ H_r = L`. -/
private lemma exists_elemAbelianChain_of_abelian_quot {G : Type*} [Group G] [Fintype G]
    (K L : Subgroup G) [K.Normal] [L.Normal] (hLK : L ≤ K)
    (hcomm : ∀ a b : K, (a : G) * b * a⁻¹ * b⁻¹ ∈ L) :
    Nonempty (ElemAbelianChain K L) := by
  classical
  -- Strong induction on `Fintype.card K`
  suffices ∀ (n : ℕ) (K : Subgroup G) [K.Normal], Fintype.card K = n →
      L ≤ K → (∀ a b : K, (a : G) * b * a⁻¹ * b⁻¹ ∈ L) → Nonempty (ElemAbelianChain K L) from
    this (Fintype.card K) K rfl hLK hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hKn hcard hLK hcomm
    by_cases heq : K = L
    · subst heq; exact ⟨ElemAbelianChain.refl K⟩
    · -- `L < K`, so `Q := K ⧸ L.subgroupOf K` is a nontrivial finite abelian group.
      let N : Subgroup K := L.subgroupOf K
      haveI : N.Normal := Subgroup.normal_subgroupOf
      let Q := K ⧸ N
      have hQ_comm : ∀ x y : Q, x * y = y * x := by
        intro x y
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
            rw [QuotientGroup.eq]
            -- Need `(a * b)⁻¹ * (b * a) ∈ N`, i.e., `b⁻¹ * a⁻¹ * b * a ∈ L`
            show ((a * b)⁻¹ * (b * a) : K).1 ∈ L
            have h1 : (a⁻¹ * b⁻¹ * a * b : G) ∈ L := by
              have := hcomm a⁻¹ b⁻¹
              simpa [mul_assoc] using this
            have h2 : ((a * b)⁻¹ * (b * a) : K).1 = b⁻¹ * a⁻¹ * b * a := by
              simp [mul_assoc]
            rw [h2]
            have h3 := hcomm b⁻¹ a⁻¹
            simpa [mul_assoc] using h3
      letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
      have hQ_gt : 1 < Fintype.card Q := by
        by_contra hle
        have hQ1 : Fintype.card Q ≤ 1 := by omega
        haveI : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hQ1
        apply heq
        refine le_antisymm ?_ hLK
        intro x hx
        have hmk : (QuotientGroup.mk ⟨x, hx⟩ : Q) = 1 := Subsingleton.elim _ _
        rw [QuotientGroup.eq_one_iff] at hmk
        exact hmk
      set p := Nat.minFac (Fintype.card Q)
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ Fintype.card Q := Nat.minFac_dvd (Fintype.card Q)
      -- By Cauchy's theorem, there is an element `q₀ ∈ Q` of order `p`.
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      obtain ⟨q₀, hq₀⟩ := exists_prime_orderOf_dvd_card p hpdvd
      -- Consider `pow_p : Q →* Q`, `x ↦ x^p`, and its range `B`.
      let powHom : Q →* Q := powMonoidHom p
      let B : Subgroup Q := powHom.range
      have hB_lt : B < ⊤ := by
        -- `powHom` is not injective since `q₀ ≠ 1` and `q₀ ^ p = 1`, hence not surjective.
        have hnotinj : ¬ Function.Injective powHom := by
          intro hinj
          have h1 : powHom q₀ = powHom 1 := by
            simp only [powHom, powMonoidHom_apply, one_pow]
            rw [← hq₀, pow_orderOf_eq_one]
          have hq1 : q₀ = 1 := hinj h1
          rw [hq1, orderOf_one] at hq₀
          exact hp.ne_one hq₀.symm
        have hnotsurj : ¬ Function.Surjective powHom :=
          mt Finite.injective_iff_surjective.mpr hnotinj
        rw [lt_top_iff_ne_top]
        intro htop
        apply hnotsurj
        intro y
        have hy : y ∈ B := by rw [htop]; trivial
        exact hy
      -- Pull `B` back to a subgroup `M ≤ K` of `G`.
      let M_sub : Subgroup K := B.comap (QuotientGroup.mk' N)
      let M : Subgroup G := M_sub.map K.subtype
      have hMK : M ≤ K := by
        rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
      have hLM : L ≤ M := by
        intro x hx
        refine ⟨⟨x, hLK hx⟩, ?_, rfl⟩
        change QuotientGroup.mk (⟨x, hLK hx⟩ : K) ∈ B
        have h1 : (QuotientGroup.mk (⟨x, hLK hx⟩ : K) : Q) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hx
        rw [h1]; exact B.one_mem
      have hM_normal : M.Normal := by
        constructor
        rintro x ⟨⟨y, hy⟩, hyB, rfl⟩ g
        have hgy : g * y * g⁻¹ ∈ K := hKn.conj_mem y hy g
        refine ⟨⟨g * y * g⁻¹, hgy⟩, ?_, rfl⟩
        -- Since `y ∈ M_sub`, `mk y = z^p` for some `z = mk w` with `w ∈ K`.
        change QuotientGroup.mk (⟨g * y * g⁻¹, hgy⟩ : K) ∈ B
        rcases hyB with ⟨z, hz⟩
        induction z using QuotientGroup.induction_on with
        | H w =>
          have hgw : g * w.1 * g⁻¹ ∈ K := hKn.conj_mem w.1 w.2 g
          refine ⟨QuotientGroup.mk ⟨g * w.1 * g⁻¹, hgw⟩, ?_⟩
          change (QuotientGroup.mk (⟨g * w.1 * g⁻¹, hgw⟩ : K) : Q) ^ p =
            QuotientGroup.mk ⟨g * y * g⁻¹, hgy⟩
          have hz' : QuotientGroup.mk (w ^ p) = (QuotientGroup.mk ⟨y, hy⟩ : Q) := by
            simpa [powHom, powMonoidHom_apply] using hz
          rw [QuotientGroup.eq] at hz'
          -- `(w^p)⁻¹ * y ∈ L`
          have hLmem : ((w ^ p : K)⁻¹ * ⟨y, hy⟩ : K).1 ∈ L := hz'
          have hconj_L : g * ((w ^ p : K)⁻¹ * ⟨y, hy⟩ : K).1 * g⁻¹ ∈ L :=
            (inferInstance : L.Normal).conj_mem _ hLmem g
          have hpow_conj : (⟨g * w.1 * g⁻¹, hgw⟩ : K) ^ p =
              ⟨g * (w.1 ^ p) * g⁻¹, hKn.conj_mem _ (K.pow_mem w.2 p) g⟩ := by
            apply Subtype.ext
            simp [conj_pow]
          rw [← QuotientGroup.mk_pow, hpow_conj, QuotientGroup.eq]
          change (g * (w.1 ^ p) * g⁻¹)⁻¹ * (g * y * g⁻¹) ∈ L
          have hcalc : (g * (w.1 ^ p) * g⁻¹)⁻¹ * (g * y * g⁻¹) =
              g * ((w.1 ^ p)⁻¹ * y) * g⁻¹ := by group
          rw [hcalc]
          simpa using hconj_L
      have hM_lt_K : M < K := by
        refine lt_of_le_of_ne hMK fun hEq => ?_
        apply hB_lt.ne
        rw [eq_top_iff]
        intro q _
        induction q using QuotientGroup.induction_on with
        | H a =>
          have haM : a.1 ∈ M := by rw [hEq]; exact a.2
          rcases haM with ⟨b, hb, hba⟩
          have hab : b = a := Subtype.ext hba
          rw [← hab]; exact hb
      have hcard_lt : Fintype.card M < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_not_surjective
          (fun x : M => (⟨x.1, hMK x.2⟩ : K))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : K → G) h)) ?_
        intro hsurj
        apply hM_lt_K.ne
        refine le_antisymm hMK fun x hx => ?_
        obtain ⟨⟨y, hyM⟩, hyx⟩ := hsurj ⟨x, hx⟩
        have : y = x := congrArg Subtype.val hyx
        exact this ▸ hyM
      have hcomm_M : ∀ a b : M, (a : G) * b * a⁻¹ * b⁻¹ ∈ L :=
        fun a b => hcomm ⟨a.1, hMK a.2⟩ ⟨b.1, hMK b.2⟩
      obtain ⟨c₂⟩ := ih (Fintype.card M) hcard_lt M rfl hLM hcomm_M
      have hcomm_step : ∀ a b : K, (a : G) * b * a⁻¹ * b⁻¹ ∈ M :=
        fun a b => hLM (hcomm a b)
      have hexp_step : ∀ a : K, (a : G) ^ p ∈ M := by
        intro a
        refine ⟨a ^ p, ?_, by simp⟩
        change QuotientGroup.mk (a ^ p) ∈ B
        exact ⟨QuotientGroup.mk a, by simp [powHom, powMonoidHom_apply]⟩
      let c₁ : ElemAbelianChain K M :=
        ElemAbelianChain.single hMK p hp hcomm_step hexp_step
      exact ⟨c₁.trans c₂⟩

/-- **Theorem 1 Step 2 (Existence of a normal elementary-abelian series):**
    Every finite solvable group `G` admits a normal series `G = G_0 ⊵ ⋯ ⊵ G_ℓ = ⊥`
    with each `G_j ⊴ G` and each factor `G_j / G_{j+1}` elementary abelian. -/
theorem exists_elemAbelianSeries (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] :
    Nonempty (ElemAbelianSeries G) := by
  classical
  -- Build a chain from `derivedSeries G k` to `⊥` by downward induction on `d - k`.
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := G)
  have hnorm_ds : ∀ k : ℕ, (Subgroup.derivedSeries G k).Normal := by
    intro k
    induction k with
    | zero => rw [Subgroup.derivedSeries_zero]; infer_instance
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_normal (Subgroup.derivedSeries G k) (Subgroup.derivedSeries G k)
  have hchain : ∀ k : ℕ, k ≤ d → Nonempty (ElemAbelianChain (Subgroup.derivedSeries G k) (Subgroup.derivedSeries G d)) := by
    intro k
    induction hrem : d - k generalizing k with
    | zero =>
      intro hk
      have hkd : k = d := by omega
      rw [hkd]
      have := hnorm_ds d
      exact ⟨ElemAbelianChain.refl (Subgroup.derivedSeries G d)⟩
    | succ r ih =>
      intro hk
      have hk1 : k + 1 ≤ d := by omega
      obtain ⟨c₂⟩ := ih (k + 1) (by omega) hk1
      have hle : Subgroup.derivedSeries G (k + 1) ≤ Subgroup.derivedSeries G k :=
        Subgroup.derivedSeries_antitone (G := G) (Nat.le_succ k)
      have hcomm : ∀ a b : Subgroup.derivedSeries G k,
          (a : G) * b * a⁻¹ * b⁻¹ ∈ Subgroup.derivedSeries G (k + 1) := by
        intro a b
        rw [Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator a.2 b.2
      have := hnorm_ds k
      have := hnorm_ds (k + 1)
      obtain ⟨c₁⟩ := exists_elemAbelianChain_of_abelian_quot
        (Subgroup.derivedSeries G k) (Subgroup.derivedSeries G (k + 1)) hle hcomm
      exact ⟨c₁.trans c₂⟩
  obtain ⟨c⟩ := hchain 0 (Nat.zero_le d)
  exact ⟨{
    len := c.len
    sub := c.sub
    sub_zero := c.sub_zero.trans (Subgroup.derivedSeries_zero G)
    sub_last := c.sub_last.trans hd
    antitone := c.antitone
    normal := c.normal
    prime := c.prime
    hp := c.hp
    comm := c.comm
    exp := c.exp
  }⟩

/-! ### 3. Quotient layers, surjective transport, sections, and non-abelian conjugation -/

section Layers

variable {G : Type*} [Group G] (S : ElemAbelianSeries G)

/-- The `j`-th quotient group `V_j = G_j / G_{j+1}` of an `ElemAbelianSeries G`. -/
abbrev ElemAbelianSeries.layer (j : Fin S.len) : Type _ :=
  (S.sub j.castSucc) ⧸ ((S.sub j.succ).subgroupOf (S.sub j.castSucc))

instance ElemAbelianSeries.layerNormal (j : Fin S.len) :
    ((S.sub j.succ).subgroupOf (S.sub j.castSucc)).Normal := by
  haveI := S.normal j.succ
  exact Subgroup.normal_subgroupOf

instance ElemAbelianSeries.layerCommGroup (j : Fin S.len) : CommGroup (S.layer j) :=
  { (inferInstance : Group (S.layer j)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
          rw [QuotientGroup.eq]
          show ((a * b)⁻¹ * (b * a) : S.sub j.castSucc).1 ∈ S.sub j.succ
          have h := S.comm j b⁻¹ a⁻¹
          have hcalc : ((a * b)⁻¹ * (b * a) : S.sub j.castSucc).1 =
              (b⁻¹ : S.sub j.castSucc).1 * (a⁻¹ : S.sub j.castSucc).1 *
              ((b⁻¹ : S.sub j.castSucc).1)⁻¹ * ((a⁻¹ : S.sub j.castSucc).1)⁻¹ := by
            simp [mul_assoc]
          rw [hcalc]; exact h }

lemma ElemAbelianSeries.layer_exp (j : Fin S.len) (v : S.layer j) :
    v ^ (S.prime j) = 1 := by
  induction v using QuotientGroup.induction_on with
  | H a =>
    change QuotientGroup.mk (a ^ (S.prime j)) = 1
    rw [QuotientGroup.eq_one_iff]
    exact S.exp j a

/-- Transported normal subgroup `H_j = π(G_j) ⊴ H` along a surjective homomorphism `π : G →* H`. -/
def ElemAbelianSeries.mapSub {H : Type*} [Group H] (π : G →* H) (j : Fin (S.len + 1)) :
    Subgroup H :=
  (S.sub j).map π

lemma ElemAbelianSeries.mapSub_normal {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin (S.len + 1)) :
    (S.mapSub π j).Normal := by
  constructor
  rintro y ⟨a, ha, rfl⟩ g
  obtain ⟨b, rfl⟩ := hπ g
  exact ⟨b * a * b⁻¹, (S.normal j).conj_mem a ha b, by simp⟩

lemma ElemAbelianSeries.mapSub_antitone {H : Type*} [Group H] (π : G →* H) (j : Fin S.len) :
    S.mapSub π j.succ ≤ S.mapSub π j.castSucc :=
  Subgroup.map_mono (S.antitone j)

lemma ElemAbelianSeries.mapSub_zero {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) : S.mapSub π 0 = ⊤ := by
  ext y
  simp only [mapSub, S.sub_zero, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
  exact hπ y

lemma ElemAbelianSeries.mapSub_last {H : Type*} [Group H] (π : G →* H) :
    S.mapSub π (Fin.last S.len) = ⊥ := by
  simp [mapSub, S.sub_last]

/-- The `j`-th transported quotient `V_{H,j} = H_j / H_{j+1}`. -/
abbrev ElemAbelianSeries.mapLayer {H : Type*} [Group H] (π : G →* H) (j : Fin S.len) : Type _ :=
  (S.mapSub π j.castSucc) ⧸ ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc))

/-- Induced surjective homomorphism `L_j : V_j →* V_{H,j}` from `π : G →* H`. -/
def ElemAbelianSeries.layerMap {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal] :
    S.layer j →* S.mapLayer π j :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc))).comp
      { toFun := fun a => ⟨π a.1, ⟨a.1, a.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) })
    (fun a ha => by
      change QuotientGroup.mk (⟨π a.1, ⟨a.1, a.2, rfl⟩⟩ : S.mapSub π j.castSucc) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨a.1, ha, rfl⟩)

lemma ElemAbelianSeries.layerMap_surjective {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal] :
    Function.Surjective (S.layerMap hπ j) := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H b =>
    rcases b.2 with ⟨a, ha, hab⟩
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    change QuotientGroup.mk ⟨π a, ⟨a, ha, rfl⟩⟩ = QuotientGroup.mk b
    congr 1
    exact Subtype.ext hab

/-- `V_{H,j}` is a commutative group of exponent `p_j`. -/
def ElemAbelianSeries.mapLayerCommGroup {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal] :
    CommGroup (S.mapLayer π j) :=
  { (inferInstance : Group (S.mapLayer π j)) with
    mul_comm := fun x y => by
      obtain ⟨a, rfl⟩ := S.layerMap_surjective hπ j x
      obtain ⟨b, rfl⟩ := S.layerMap_surjective hπ j y
      rw [← map_mul, ← map_mul, mul_comm] }

lemma ElemAbelianSeries.mapLayer_exp {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal]
    (v : S.mapLayer π j) :
    v ^ (S.prime j) = 1 := by
  obtain ⟨a, rfl⟩ := S.layerMap_surjective hπ j v
  rw [← map_pow, S.layer_exp j a, map_one]

/-- Conjugation automorphism `Ad_j(h) : V_{H,j} ≃* V_{H,j}` induced by `x ↦ h * x * h⁻¹`. -/
def ElemAbelianSeries.conjAut {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal] (h : H) :
    S.mapLayer π j ≃* S.mapLayer π j :=
  let conjSub (g : H) : S.mapSub π j.castSucc →* S.mapSub π j.castSucc :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, (S.mapSub_normal hπ j.castSucc).conj_mem x.1 x.2 g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  let conjQuot (g : H) : S.mapLayer π j →* S.mapLayer π j :=
    QuotientGroup.lift _
      ((QuotientGroup.mk' _).comp (conjSub g))
      (fun a ha => by
        change QuotientGroup.mk (conjSub g a) = 1
        rw [QuotientGroup.eq_one_iff]
        exact (S.mapSub_normal hπ j.succ).conj_mem a.1 ha g)
  { toFun := conjQuot h
    invFun := conjQuot h⁻¹
    left_inv := fun v => by
      induction v using QuotientGroup.induction_on with
      | H a =>
        change QuotientGroup.mk (conjSub h⁻¹ (conjSub h a)) = QuotientGroup.mk a
        congr 1; apply Subtype.ext; simp [conjSub, mul_assoc]
    right_inv := fun v => by
      induction v using QuotientGroup.induction_on with
      | H a =>
        change QuotientGroup.mk (conjSub h (conjSub h⁻¹ a)) = QuotientGroup.mk a
        congr 1; apply Subtype.ext; simp [conjSub, mul_assoc]
    map_mul' := (conjQuot h).map_mul }

lemma ElemAbelianSeries.conjAut_mk {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal]
    (h : H) (a : S.mapSub π j.castSucc) :
    S.conjAut hπ j h (QuotientGroup.mk a) =
      QuotientGroup.mk ⟨h * a.1 * h⁻¹, (S.mapSub_normal hπ j.castSucc).conj_mem a.1 a.2 h⟩ :=
  rfl

/-- **Theorem 1 Step 3 (Algebraic cancellation and non-abelian conjugation identity):**
    Given `x = x_pre * x_rem` with `x_rem = x_cur * x_tail` (`x_cur ∈ G_j`, `x_tail ∈ G_{j+1}`),
    and `n = n_pre * n_rem` with `n_rem = n_cur * n_tail` (`n_cur ∈ H_j`, `n_tail ∈ H_{j+1}`),
    forming `w := (π x_pre)⁻¹ * (π x * n) * n_pre⁻¹` lands in `H_j`, and its projection to
    `V_{H,j} = H_j / H_{j+1}` equals `L_j(q_j(x_cur)) * Ad_j(n_pre)(q_{H,j}(n_cur))`. -/
theorem ElemAbelianSeries.conj_cancel_identity {H : Type*} [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (j : Fin S.len)
    [hn : ((S.mapSub π j.succ).subgroupOf (S.mapSub π j.castSucc)).Normal]
    (x_pre : G) (x_cur : S.sub j.castSucc) (x_tail : S.sub j.succ)
    (n_pre : H) (n_cur : S.mapSub π j.castSucc) (n_tail : S.mapSub π j.succ) :
    let x : G := x_pre * (x_cur.1 * x_tail.1)
    let n : H := n_pre * (n_cur.1 * n_tail.1)
    let z : H := π x * n
    let w : H := (π x_pre)⁻¹ * z * n_pre⁻¹
    ∃ hw : w ∈ S.mapSub π j.castSucc,
      (QuotientGroup.mk (⟨w, hw⟩ : S.mapSub π j.castSucc) : S.mapLayer π j) =
        S.layerMap hπ j (QuotientGroup.mk x_cur) *
          S.conjAut hπ j n_pre (QuotientGroup.mk n_cur) := by
  dsimp only
  have hx_rem : x_cur.1 * x_tail.1 ∈ S.sub j.castSucc :=
    (S.sub j.castSucc).mul_mem x_cur.2 (S.antitone j x_tail.2)
  have hn_rem : n_cur.1 * n_tail.1 ∈ S.mapSub π j.castSucc :=
    (S.mapSub π j.castSucc).mul_mem n_cur.2 (S.mapSub_antitone π j n_tail.2)
  have hw_eq : (π x_pre)⁻¹ * (π (x_pre * (x_cur.1 * x_tail.1)) * (n_pre * (n_cur.1 * n_tail.1))) * n_pre⁻¹ =
      π (x_cur.1 * x_tail.1) * (n_pre * (n_cur.1 * n_tail.1) * n_pre⁻¹) := by
    rw [map_mul]; group
  have hw_mem : (π x_pre)⁻¹ * (π (x_pre * (x_cur.1 * x_tail.1)) * (n_pre * (n_cur.1 * n_tail.1))) * n_pre⁻¹ ∈
      S.mapSub π j.castSucc := by
    rw [hw_eq]
    exact (S.mapSub π j.castSucc).mul_mem ⟨_, hx_rem, rfl⟩
      ((S.mapSub_normal hπ j.castSucc).conj_mem _ hn_rem n_pre)
  refine ⟨hw_mem, ?_⟩
  rw [S.conjAut_mk hπ j n_pre n_cur]
  change QuotientGroup.mk (⟨_, hw_mem⟩ : S.mapSub π j.castSucc) =
    QuotientGroup.mk (⟨π x_cur.1, ⟨x_cur.1, x_cur.2, rfl⟩⟩ : S.mapSub π j.castSucc) *
    QuotientGroup.mk (⟨n_pre * n_cur.1 * n_pre⁻¹,
      (S.mapSub_normal hπ j.castSucc).conj_mem n_cur.1 n_cur.2 n_pre⟩ : S.mapSub π j.castSucc)
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  -- Need `w⁻¹ * (π x_cur * (n_pre * n_cur * n_pre⁻¹)) ∈ H_{j+1}`
  have hdiff : ((π x_pre)⁻¹ * (π (x_pre * (x_cur.1 * x_tail.1)) * (n_pre * (n_cur.1 * n_tail.1))) * n_pre⁻¹)⁻¹ *
      (π x_cur.1 * (n_pre * n_cur.1 * n_pre⁻¹)) =
      (n_pre * n_tail.1⁻¹ * n_pre⁻¹) *
        ((n_pre * n_cur.1⁻¹ * n_pre⁻¹) * (π x_tail.1)⁻¹ * (n_pre * n_cur.1⁻¹ * n_pre⁻¹)⁻¹) := by
    rw [hw_eq, map_mul]; group
  change ((π x_pre)⁻¹ * (π (x_pre * (x_cur.1 * x_tail.1)) * (n_pre * (n_cur.1 * n_tail.1))) * n_pre⁻¹)⁻¹ *
      (π x_cur.1 * (n_pre * n_cur.1 * n_pre⁻¹)) ∈ S.mapSub π j.succ
  rw [hdiff]
  refine (S.mapSub π j.succ).mul_mem ?_ ?_
  · exact (S.mapSub_normal hπ j.succ).conj_mem _ ((S.mapSub π j.succ).inv_mem n_tail.2) n_pre
  · exact (S.mapSub_normal hπ j.succ).conj_mem _
      ((S.mapSub π j.succ).inv_mem ⟨x_tail.1, x_tail.2, rfl⟩) _

end Layers

/-! ### 4. Sections and unique layer decomposition for any normal series -/

section Decomposition

/-- Set-theoretic section of a quotient `A ⧸ N` sending `1 ↦ 1`. -/
noncomputable def quotientSection {A : Type*} [Group A] (N : Subgroup A) [N.Normal] :
    (A ⧸ N) → A := fun q =>
  letI := Classical.decEq (A ⧸ N)
  if q = 1 then 1 else Quotient.out q

lemma quotientSection_one {A : Type*} [Group A] (N : Subgroup A) [N.Normal] :
    quotientSection N 1 = 1 := by
  simp [quotientSection]

lemma mk_quotientSection {A : Type*} [Group A] (N : Subgroup A) [N.Normal] (q : A ⧸ N) :
    (QuotientGroup.mk (quotientSection N q) : A ⧸ N) = q := by
  unfold quotientSection
  split_ifs with h
  · rw [h]; rfl
  · exact Quotient.out_eq q

/-- Given a finite chain `sub : Fin (len + 1) → Subgroup G` with `sub 0 = ⊤`, `sub (last) = ⊥`,
    `sub (j+1) ≤ sub j`, and sections `σ j : V_j → sub j`, every element of `G` is uniquely
    represented as `∏_{j=0}^{len-1} (σ j (coords j)).1`. -/
def seriesAssemble {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) : G :=
  (List.finRange len).foldr (fun j acc => (σ j (coords j)).1 * acc) 1

/-- Prefix product `∏_{i < j} σ_i(coords i)`. -/
def seriesPrefix {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (k : ℕ) : G :=
  ((List.finRange len).take k).foldr (fun j acc => (σ j (coords j)).1 * acc) 1

/-- Suffix product `∏_{i ≥ j} σ_i(coords i)`. -/
def seriesSuffix {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (k : ℕ) : G :=
  ((List.finRange len).drop k).foldr (fun j acc => (σ j (coords j)).1 * acc) 1

private lemma foldr_mul_append {G : Type*} [Group G] {α : Type*} (f : α → G) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun a acc => f a * acc) 1 =
      l₁.foldr (fun a acc => f a * acc) 1 * l₂.foldr (fun a acc => f a * acc) 1 := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih, mul_assoc]

lemma seriesAssemble_eq_prefix_mul_suffix {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (k : ℕ) :
    seriesAssemble sub σ coords =
      seriesPrefix sub σ coords k * seriesSuffix sub σ coords k := by
  unfold seriesAssemble seriesPrefix seriesSuffix
  rw [← foldr_mul_append, List.take_append_drop]

lemma seriesSuffix_step {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (j : Fin len) :
    seriesSuffix sub σ coords j.val =
      (σ j (coords j)).1 * seriesSuffix sub σ coords (j.val + 1) := by
  unfold seriesSuffix
  have hdrop : (List.finRange len).drop j.val = j :: (List.finRange len).drop (j.val + 1) := by
    have hlt : j.val < (List.finRange len).length := by simp [j.isLt]
    rw [List.drop_eq_getElem_cons hlt]
    simp
  rw [hdrop]
  rfl

lemma seriesPrefix_step {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (j : Fin len) :
    seriesPrefix sub σ coords (j.val + 1) =
      seriesPrefix sub σ coords j.val * (σ j (coords j)).1 := by
  unfold seriesPrefix
  have htake : (List.finRange len).take (j.val + 1) = (List.finRange len).take j.val ++ [j] := by
    have hlt : j.val < (List.finRange len).length := by simp [j.isLt]
    rw [List.take_succ_eq_append_getElem hlt]
    simp
  rw [htake, foldr_mul_append]
  simp

lemma seriesSuffix_mem {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (hant : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (coords : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
    (k : Fin (len + 1)) :
    seriesSuffix sub σ coords k.val ∈ sub k := by
  have hmono : ∀ a b : Fin (len + 1), a ≤ b → sub b ≤ sub a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have hb0 : 0 < b.val := by omega
      let b' : Fin len := ⟨b.val - 1, by omega⟩
      have hb'_succ : b'.succ = b := Fin.ext (by simp [b']; omega)
      have hab' : a ≤ b'.castSucc := by show a.val ≤ b.val - 1; omega
      have h1 := hant b'
      rw [hb'_succ] at h1
      exact h1.trans (ih b'.castSucc hab' (by simp [b']; omega))
  unfold seriesSuffix
  suffices ∀ (l : List (Fin len)), (∀ j ∈ l, k ≤ j.castSucc) →
      l.foldr (fun j acc => (σ j (coords j)).1 * acc) 1 ∈ sub k by
    apply this
    intro j hj
    rw [List.mem_iff_getElem] at hj
    obtain ⟨m, hm, rfl⟩ := hj
    simp only [List.getElem_drop, List.getElem_finRange]
    show k.val ≤ k.val + m
    omega
  intro l hl
  induction l with
  | nil => exact (sub k).one_mem
  | cons j t ih =>
    simp only [List.foldr_cons]
    refine (sub k).mul_mem ?_ (ih fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
    exact hmono k j.castSucc (hl j List.mem_cons_self) (σ j (coords j)).2

/-- `seriesAssemble` is bijective when `σ` are sections (`mk (σ j v) = v`), `sub 0 = ⊤`,
    `sub (last) = ⊥`, and `sub` is antitone. -/
theorem seriesAssemble_bijective {G : Type*} [Group G] {len : ℕ}
    (sub : Fin (len + 1) → Subgroup G)
    (h0 : sub 0 = ⊤) (hlast : sub (Fin.last len) = ⊥)
    (hant : ∀ j : Fin len, sub j.succ ≤ sub j.castSucc)
    (hnorm : ∀ j : Fin len, ((sub j.succ).subgroupOf (sub j.castSucc)).Normal)
    (σ : ∀ j : Fin len, ((sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) → sub j.castSucc)
    (hσ : ∀ j v, (QuotientGroup.mk (σ j v) : (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) = v) :
    Function.Bijective (seriesAssemble sub σ) := by
  have hmono : ∀ a b : Fin (len + 1), a ≤ b → sub b ≤ sub a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have hb0 : 0 < b.val := by omega
      let b' : Fin len := ⟨b.val - 1, by omega⟩
      have hb'_succ : b'.succ = b := Fin.ext (by simp [b']; omega)
      have hab' : a ≤ b'.castSucc := by show a.val ≤ b.val - 1; omega
      have h1 := hant b'
      rw [hb'_succ] at h1
      exact h1.trans (ih b'.castSucc hab' (by simp [b']; omega))
  constructor
  · -- Injectivity: by induction on `j : Fin len`
    intro c₁ c₂ heq
    have hidx : ∀ k : ℕ, (hk : k ≤ len) →
        (∀ j : Fin len, j.val < k → c₁ j = c₂ j) ∧
        seriesSuffix sub σ c₁ k = seriesSuffix sub σ c₂ k := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun j hj => (Nat.not_lt_zero _ hj).elim, ?_⟩
        simpa [seriesSuffix, seriesAssemble] using heq
      | succ k ih =>
        intro hk
        obtain ⟨hprev, hsuf⟩ := ih (Nat.le_of_succ_le hk)
        let j : Fin len := ⟨k, hk⟩
        have hstep1 := seriesSuffix_step sub σ c₁ j
        have hstep2 := seriesSuffix_step sub σ c₂ j
        rw [hstep1, hstep2] at hsuf
        have ht1 : seriesSuffix sub σ c₁ (k + 1) ∈ sub j.succ :=
          seriesSuffix_mem sub hant σ c₁ j.succ
        have ht2 : seriesSuffix sub σ c₂ (k + 1) ∈ sub j.succ :=
          seriesSuffix_mem sub hant σ c₂ j.succ
        haveI := hnorm j
        have hcj : c₁ j = c₂ j := by
          rw [← hσ j (c₁ j), ← hσ j (c₂ j), QuotientGroup.eq]
          show ((σ j (c₁ j))⁻¹ * (σ j (c₂ j)) : sub j.castSucc).1 ∈ sub j.succ
          have hmul : (σ j (c₁ j)).1⁻¹ * (σ j (c₂ j)).1 =
              seriesSuffix sub σ c₁ (k + 1) * (seriesSuffix sub σ c₂ (k + 1))⁻¹ := by
            have h1 := congrArg (fun x => (σ j (c₁ j)).1⁻¹ * x * (seriesSuffix sub σ c₂ (k + 1))⁻¹) hsuf
            have hlhs : (σ j (c₁ j)).1⁻¹ * ((σ j (c₁ j)).1 * seriesSuffix sub σ c₁ (k + 1)) *
                (seriesSuffix sub σ c₂ (k + 1))⁻¹ =
                seriesSuffix sub σ c₁ (k + 1) * (seriesSuffix sub σ c₂ (k + 1))⁻¹ := by group
            have hrhs : (σ j (c₁ j)).1⁻¹ * ((σ j (c₂ j)).1 * seriesSuffix sub σ c₂ (k + 1)) *
                (seriesSuffix sub σ c₂ (k + 1))⁻¹ =
                (σ j (c₁ j)).1⁻¹ * (σ j (c₂ j)).1 := by group
            rw [hlhs, hrhs] at h1
            exact h1.symm
          rw [show ((σ j (c₁ j))⁻¹ * (σ j (c₂ j)) : sub j.castSucc).1 =
            (σ j (c₁ j)).1⁻¹ * (σ j (c₂ j)).1 from rfl, hmul]
          exact (sub j.succ).mul_mem ht1 ((sub j.succ).inv_mem ht2)
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases hik : i.val < k
          · exact hprev i hik
          · have : i = j := Fin.ext (by show i.val = k; omega)
            rw [this]; exact hcj
        · rw [hcj] at hsuf
          exact mul_left_cancel hsuf
    funext j
    exact (hidx len le_rfl).1 j j.isLt
  · -- Surjectivity: greedily extract `coords j` for `j = 0, ..., len - 1`
    intro g
    -- Build recursively for `k = 0, ..., len` a prefix of coordinates and remainder `rem ∈ sub k`
    have hrec : ∀ k : ℕ, (hk : k ≤ len) →
        ∃ (c : ∀ j : Fin len, (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
          (r : sub ⟨k, Nat.lt_succ_of_le hk⟩),
          g = seriesPrefix sub σ c k * r.1 := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => 1, ⟨g, by change g ∈ sub 0; rw [h0]; trivial⟩, ?_⟩
        simp [seriesPrefix]
      | succ k ih =>
        intro hk
        obtain ⟨c, r, hr⟩ := ih (Nat.le_of_succ_le hk)
        let j : Fin len := ⟨k, hk⟩
        haveI := hnorm j
        let v := (QuotientGroup.mk r : (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc)))
        let c' : ∀ i : Fin len, (sub i.castSucc) ⧸ ((sub i.succ).subgroupOf (sub i.castSucc)) :=
          fun i => if h : i = j then h ▸ v else c i
        have hpref_eq : seriesPrefix sub σ c' k = seriesPrefix sub σ c k := by
          unfold seriesPrefix
          have hcongr : ∀ i ∈ (List.finRange len).take k, (σ i (c' i)).1 = (σ i (c i)).1 := by
            intro i hi
            rw [List.mem_iff_getElem] at hi
            obtain ⟨m, hm, rfl⟩ := hi
            have hmlt : m < k := by
              rw [List.length_take] at hm
              exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
            have hne : ((List.finRange len).take k)[m] ≠ j := by
              intro heq
              have hval : (((List.finRange len).take k)[m]).val = m := by simp
              have := congrArg Fin.val heq
              dsimp [j] at this; omega
            dsimp only [c']
            rw [dif_neg hne]
          have hfold : ∀ (l : List (Fin len)), (∀ i ∈ l, (σ i (c' i)).1 = (σ i (c i)).1) →
              l.foldr (fun j acc => (σ j (c' j)).1 * acc) 1 =
              l.foldr (fun j acc => (σ j (c j)).1 * acc) 1 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t iht =>
              simp only [List.foldr_cons]
              rw [hl a List.mem_cons_self, iht fun i hi => hl i (List.mem_cons_of_mem _ hi)]
          exact hfold _ hcongr
        have hr'_mem : (σ j v).1⁻¹ * r.1 ∈ sub j.succ := by
          have hq : (QuotientGroup.mk (σ j v) : (sub j.castSucc) ⧸ ((sub j.succ).subgroupOf (sub j.castSucc))) =
              QuotientGroup.mk r := hσ j v
          rw [QuotientGroup.eq] at hq
          exact hq
        refine ⟨c', ⟨(σ j v).1⁻¹ * r.1, hr'_mem⟩, ?_⟩
        rw [seriesPrefix_step sub σ c' j, hpref_eq]
        have hc'j : c' j = v := by simp [c']
        rw [hc'j, mul_assoc, mul_inv_cancel_left]
        exact hr
    obtain ⟨c, r, hr⟩ := hrec len le_rfl
    have hr1 : r.1 = 1 := by
      have hmem : r.1 ∈ sub (Fin.last len) := r.2
      rw [hlast] at hmem
      exact hmem
    refine ⟨c, ?_⟩
    have hpref_all : seriesPrefix sub σ c len = seriesAssemble sub σ c := by
      unfold seriesPrefix seriesAssemble
      rw [List.take_of_length_le (by simp)]
    rw [← hpref_all, hr, hr1, mul_one]

end Decomposition

/-! ### 5. Uniformity of random linear evaluation over `ZMod p` -/

section UniformLinear

/-- For any finite `ZMod p`-vector space `V` (`p` prime) and any nonzero vector
    `v : Fin k → ZMod p`, the evaluation map `(b : Fin k → V) ↦ ∑ i, v i • b i`
    has equal fiber cardinality `|V| ^ (k - 1)` over every `y : V`. -/
theorem card_linear_eval_fiber {p : ℕ} [Fact (Nat.Prime p)] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] {k : ℕ}
    (v : Fin k → ZMod p) (hv : v ≠ 0) (y : V) :
    (Finset.univ.filter (fun b : Fin k → V => ∑ i : Fin k, v i • b i = y)).card *
      Fintype.card V = Fintype.card (Fin k → V) := by
  classical
  have hex : ∃ i₀ : Fin k, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  -- Bijection between `(fiber y) × V` and `(Fin k → V)`:
  -- send `(b, w)` to `Function.update b i₀ w`!
  let F := Finset.univ.filter (fun b : Fin k → V => ∑ i : Fin k, v i • b i = y)
  have hbij : Fintype.card (F × V) = Fintype.card (Fin k → V) := by
    refine Fintype.card_congr
      { toFun := fun p => Function.update p.1.1 i₀ p.2
        invFun := fun b =>
          let w₀ := (v i₀)⁻¹ • (y - ∑ i ∈ Finset.univ.erase i₀, v i • b i)
          let b' := Function.update b i₀ w₀
          have hb' : b' ∈ F := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hrest : ∑ i ∈ Finset.univ.erase i₀, v i • b' i =
                ∑ i ∈ Finset.univ.erase i₀, v i • b i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [b', Finset.ne_of_mem_erase hi]
            rw [hrest]
            simp only [b', Function.update_self, w₀]
            rw [← mul_smul, mul_inv_cancel₀ hi₀, one_smul, sub_add_cancel]
          (⟨b', hb'⟩, b i₀)
        left_inv := fun ⟨⟨b, hb⟩, w⟩ => by
          ext i
          · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            by_cases hi : i = i₀
            · rw [hi]
              simp only [Function.update_self]
              have hrest : ∑ j ∈ Finset.univ.erase i₀, v j • Function.update b i₀ w j =
                  ∑ j ∈ Finset.univ.erase i₀, v j • b j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp [Finset.ne_of_mem_erase hj]
              rw [hrest, ← hb, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                add_sub_cancel_right, ← mul_smul, inv_mul_cancel₀ hi₀, one_smul]
            · simp [hi]
          · simp
        right_inv := fun b => by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi] }
  simpa [Fintype.card_prod, Fintype.card_coe] using hbij

/-- Under a surjective `ZMod p`-linear map `L : V →ₗ[ZMod p] W`, a bijective map `φ : W → W`,
    and a shift `n : W`, for any nonzero `v : Fin k → ZMod p` and any subset `T : Finset W`,
    the fraction of `b : Fin k → V` landing in `T` is `|T| / |W|`. -/
theorem card_linear_image_hit {p : ℕ} [Fact (Nat.Prime p)]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [DecidableEq W]
    (L : V →ₗ[ZMod p] W) (hL : Function.Surjective L)
    (φ : W ≃ W) (n : W) {k : ℕ} (v : Fin k → ZMod p) (hv : v ≠ 0) (T : Finset W) :
    ((Finset.univ.filter (fun b : Fin k → V => φ (L (∑ i : Fin k, v i • b i)) + n ∈ T)).card : ℝ) *
      (Fintype.card W : ℝ) = (T.card : ℝ) * (Fintype.card (Fin k → V) : ℝ) := by
  classical
  -- First, for each fixed `y : W`, count `b` with `L (∑ i, v i • b i) = y`.
  -- Note `L (∑ i, v i • b i) = ∑ i, v i • L (b i)`.
  -- Better: fiber of `L` over any `w : W` has size `|V| / |W|` (since `L` is a surjective group hom).
  have hL_fiber : ∀ w : W,
      (Finset.univ.filter (fun x : V => L x = w)).card * Fintype.card W = Fintype.card V := by
    intro w
    obtain ⟨x₀, rfl⟩ := hL w
    have hker : ∀ w' : W, (Finset.univ.filter (fun x : V => L x = w')).card =
        (Finset.univ.filter (fun x : V => L x = 0)).card := by
      intro w'
      obtain ⟨x₁, rfl⟩ := hL w'
      refine Finset.card_bij (fun x _ => x - x₁) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [map_sub, hx, sub_self]
      · intro a₁ _ a₂ _ h; exact sub_left_inj.mp h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨y + x₁, ?_, add_sub_cancel_right y x₁⟩
        simp [map_add, hy]
    have hsum : ∑ w' : W, (Finset.univ.filter (fun x : V => L x = w')).card = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ
        ext x; simp
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
    rw [← hsum]
    calc (Finset.univ.filter (fun x : V => L x = L x₀)).card * Fintype.card W
        = ∑ _w' : W, (Finset.univ.filter (fun x : V => L x = 0)).card := by
          rw [hker (L x₀), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ w' : W, (Finset.univ.filter (fun x : V => L x = w')).card :=
          Finset.sum_congr rfl fun w' _ => (hker w').symm
  -- Now count `b : Fin k → V` with `φ (L (∑ i, v i • b i)) + n = t` for each `t ∈ T`.
  have hsingle : ∀ t : W,
      (Finset.univ.filter (fun b : Fin k → V => φ (L (∑ i : Fin k, v i • b i)) + n = t)).card *
        Fintype.card W = Fintype.card (Fin k → V) := by
    intro t
    set w := φ.symm (t - n)
    have hiff : ∀ b : Fin k → V,
        (φ (L (∑ i : Fin k, v i • b i)) + n = t) ↔ L (∑ i : Fin k, v i • b i) = w := by
      intro b
      constructor
      · intro h
        have h1 : φ (L (∑ i : Fin k, v i • b i)) = t - n := eq_sub_of_add_eq h
        simpa [w] using congrArg φ.symm h1
      · intro h
        rw [h, Equiv.apply_symm_apply, sub_add_cancel]
    simp_rw [hiff]
    -- Partition by `x = ∑ i, v i • b i ∈ L⁻¹(w)`
    have hpart : (Finset.univ.filter (fun b : Fin k → V => L (∑ i : Fin k, v i • b i) = w)).card =
        ∑ x ∈ Finset.univ.filter (fun x : V => L x = w),
          (Finset.univ.filter (fun b : Fin k → V => ∑ i : Fin k, v i • b i = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext b; simp
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact hne (hb₁.symm.trans hb₂)
    have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
    have hmul : (Finset.univ.filter (fun b : Fin k → V => L (∑ i : Fin k, v i • b i) = w)).card *
        Fintype.card W * Fintype.card V =
        Fintype.card (Fin k → V) * Fintype.card V := by
      rw [hpart, Finset.sum_mul, Finset.sum_mul]
      calc ∑ x ∈ Finset.univ.filter (fun x : V => L x = w),
              (Finset.univ.filter (fun b : Fin k → V => ∑ i : Fin k, v i • b i = x)).card *
                Fintype.card W * Fintype.card V
          = ∑ x ∈ Finset.univ.filter (fun x : V => L x = w),
              ((Finset.univ.filter (fun b : Fin k → V => ∑ i : Fin k, v i • b i = x)).card *
                Fintype.card V) * Fintype.card W := by
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ _x ∈ Finset.univ.filter (fun x : V => L x = w),
              Fintype.card (Fin k → V) * Fintype.card W := by
            refine Finset.sum_congr rfl fun x _ => by rw [card_linear_eval_fiber v hv x]
        _ = (Finset.univ.filter (fun x : V => L x = w)).card *
              (Fintype.card (Fin k → V) * Fintype.card W) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = Fintype.card (Fin k → V) *
              ((Finset.univ.filter (fun x : V => L x = w)).card * Fintype.card W) := by ring
        _ = Fintype.card (Fin k → V) * Fintype.card V := by rw [hL_fiber w]
    exact Nat.eq_of_mul_eq_mul_right hVpos hmul
  -- Sum over `t ∈ T`
  have hTpart : (Finset.univ.filter (fun b : Fin k → V => φ (L (∑ i : Fin k, v i • b i)) + n ∈ T)).card =
      ∑ t ∈ T, (Finset.univ.filter (fun b : Fin k → V => φ (L (∑ i : Fin k, v i • b i)) + n = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext b; simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact hne (hb₁.symm.trans hb₂)
  have hnat : (Finset.univ.filter (fun b : Fin k → V => φ (L (∑ i : Fin k, v i • b i)) + n ∈ T)).card *
      Fintype.card W = T.card * Fintype.card (Fin k → V) := by
    rw [hTpart, Finset.sum_mul]
    calc ∑ t ∈ T, (Finset.univ.filter (fun b : Fin k → V =>
            φ (L (∑ i : Fin k, v i • b i)) + n = t)).card * Fintype.card W
        = ∑ _t ∈ T, Fintype.card (Fin k → V) := Finset.sum_congr rfl fun t _ => hsingle t
      _ = T.card * Fintype.card (Fin k → V) := by rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hnat

end UniformLinear

end InfoTheory.PaperProofs.MacMaxErrorSwitching
