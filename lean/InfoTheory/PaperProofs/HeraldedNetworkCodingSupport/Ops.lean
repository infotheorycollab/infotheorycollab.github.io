import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Operations on restrictions (Lemma 3, Appendix B)

We formalize per-message-alphabet restrictions (`MultiHeralded`, `MultiSigned`) on a fixed
network `G = (V, E)` and prove that all five operations of Lemma 3 (Product, Shrinking, Padding,
Forgetting, Regrouping) preserve heralded restrictions, signed restrictions over any field `F`,
and 0/1 restrictions (with the at-most-one-output-per-view condition for Forgetting).
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Ops

open InfoTheory.PaperProofs.HeraldedNetworkCoding

/-! ### Per-message-alphabet restrictions -/

/-- Local output alphabet at `v` when message `i` has alphabet `Fin (q i)`. -/
abbrev MultiOut (N : Net) (q : Fin N.a → ℕ) (v : Fin N.nv) : Type :=
  ∀ i : N.Seen v, Fin (q i.1)

/-- Global consistency of local outputs with per-message alphabets `q`. -/
def MultiConsistent (N : Net) (q : Fin N.a → ℕ) (x : ∀ v, MultiOut N q v) : Prop :=
  ∃ m : ∀ i : Fin N.a, Fin (q i), ∀ v (i : N.Seen v), x v i = m i.1

/-- Demand tensor over `ℝ` with per-message alphabets `q`. -/
noncomputable def multiDemand (N : Net) (q : Fin N.a → ℕ) (x : ∀ v, MultiOut N q v) : ℝ := by
  classical exact if MultiConsistent N q x then 1 else 0

/-- A heralded restriction with per-message alphabets `q`. -/
structure MultiHeralded (N : Net) (q : Fin N.a → ℕ) (D r : ℕ) where
  M : ∀ v : Fin N.nv, MultiOut N q v → (N.Inc v → Fin D) → Fin r → ℝ
  nonneg : ∀ v x τ s, 0 ≤ M v x τ s
  eq : ∀ x : (∀ v, MultiOut N q v),
    multiDemand N q x = ∑ t : Fin N.b → Fin D, ∑ s : Fin r, ∏ v, M v (x v) (N.localIn t v) s

/-- 0/1 property for a per-message-alphabet heralded restriction. -/
def MultiZeroOne {N : Net} {q : Fin N.a → ℕ} {D r : ℕ} (H : MultiHeralded N q D r) : Prop :=
  ∀ v x τ s, H.M v x τ s = 0 ∨ H.M v x τ s = 1

/-- Each local map has at most one nonzero output per view `(τ, s)`. -/
def AtMostOneOutput {N : Net} {q : Fin N.a → ℕ} {D r : ℕ} (H : MultiHeralded N q D r) : Prop :=
  ∀ v τ s x₁ x₂, H.M v x₁ τ s ≠ 0 → H.M v x₂ τ s ≠ 0 → x₁ = x₂

/-- A signed restriction over a field `F` with per-message alphabets `q`. -/
structure MultiSigned (F : Type*) [Field F] (N : Net) (q : Fin N.a → ℕ) (D r : ℕ) where
  M : ∀ v : Fin N.nv, MultiOut N q v → (N.Inc v → Fin D) → Fin r → F
  eq : ∀ x : (∀ v, MultiOut N q v),
    (by classical exact if MultiConsistent N q x then (1 : F) else 0) =
      ∑ t : Fin N.b → Fin D, ∑ s : Fin r, ∏ v, M v (x v) (N.localIn t v) s

/-! ### Conversion between uniform and per-message alphabets -/

def ofHeralded {N : Net} {q D r : ℕ} (H : N.Heralded q D r) : MultiHeralded N (fun _ => q) D r where
  M := H.M
  nonneg := H.nonneg
  eq := H.eq

def toHeralded {N : Net} {q D r : ℕ} (H : MultiHeralded N (fun _ => q) D r) : N.Heralded q D r where
  M := H.M
  nonneg := H.nonneg
  eq := H.eq

theorem ofHeralded_zeroOne {N : Net} {q D r : ℕ} {H : N.Heralded q D r}
    (h01 : N.ZeroOneHeralded H) : MultiZeroOne (ofHeralded H) := h01

theorem toHeralded_zeroOne {N : Net} {q D r : ℕ} {H : MultiHeralded N (fun _ => q) D r}
    (h01 : MultiZeroOne H) : N.ZeroOneHeralded (toHeralded H) := h01

def ofSigned {F : Type*} [Field F] {N : Net} {q D r : ℕ} (S : N.Signed F q D r) :
    MultiSigned F N (fun _ => q) D r where
  M := S.M
  eq := S.eq

def toSigned {F : Type*} [Field F] {N : Net} {q D r : ℕ} (S : MultiSigned F N (fun _ => q) D r) :
    N.Signed F q D r where
  M := S.M
  eq := S.eq

/-! ### Operation 1: Product -/

/-- Non-dependent disjoint sum of functions on `Fin (a₁ + a₂)`. -/
def addFn {a₁ a₂ : ℕ} {α : Type*} (f : Fin a₁ → α) (g : Fin a₂ → α) (i : Fin (a₁ + a₂)) : α :=
  if h : i.val < a₁ then f ⟨i.val, h⟩ else g ⟨i.val - a₁, by have := i.isLt; omega⟩

@[simp] lemma addFn_castAdd {a₁ a₂ : ℕ} {α : Type*} (f : Fin a₁ → α) (g : Fin a₂ → α) (i : Fin a₁) :
    addFn f g (Fin.castAdd a₂ i) = f i := by
  simp [addFn, i.isLt]

@[simp] lemma addFn_natAdd {a₁ a₂ : ℕ} {α : Type*} (f : Fin a₁ → α) (g : Fin a₂ → α) (i : Fin a₂) :
    addFn f g (Fin.natAdd a₁ i) = g i := by
  have h : ¬ (a₁ + i.val < a₁) := by omega
  simp [addFn, h]

/-- Network obtained by juxtaposing the message demands of two networks on the same graph. -/
abbrev netProd (N : Net) (a₂ : ℕ) (sees₂ : Fin a₂ → Finset (Fin N.nv)) : Net where
  nv := N.nv
  b := N.b
  a := N.a + a₂
  src := N.src
  dst := N.dst
  sees := addFn N.sees sees₂

/-- Second factor network on the same graph. -/
abbrev netWithDemands (N : Net) (a₂ : ℕ) (sees₂ : Fin a₂ → Finset (Fin N.nv)) : Net where
  nv := N.nv
  b := N.b
  a := a₂
  src := N.src
  dst := N.dst
  sees := sees₂

private def projOutLeft (N : Net) (a₂ : ℕ) (sees₂ : Fin a₂ → Finset (Fin N.nv))
    (q₁ : Fin N.a → ℕ) (q₂ : Fin a₂ → ℕ) (v : Fin N.nv)
    (x : MultiOut (netProd N a₂ sees₂) (addFn q₁ q₂) v) : MultiOut N q₁ v :=
  fun i => ⟨(x ⟨Fin.castAdd a₂ i.1, by simp [netProd, i.2]⟩).val,
    by have h := (x ⟨Fin.castAdd a₂ i.1, by simp [netProd, i.2]⟩).isLt; simpa using h⟩

private def projOutRight (N : Net) (a₂ : ℕ) (sees₂ : Fin a₂ → Finset (Fin N.nv))
    (q₁ : Fin N.a → ℕ) (q₂ : Fin a₂ → ℕ) (v : Fin N.nv)
    (x : MultiOut (netProd N a₂ sees₂) (addFn q₁ q₂) v) :
    MultiOut (netWithDemands N a₂ sees₂) q₂ v :=
  fun i => ⟨(x ⟨Fin.natAdd N.a i.1, by simp [netProd, i.2]⟩).val,
    by have h := (x ⟨Fin.natAdd N.a i.1, by simp [netProd, i.2]⟩).isLt; simpa using h⟩

private lemma multiConsistent_prod_iff (N : Net) (a₂ : ℕ) (sees₂ : Fin a₂ → Finset (Fin N.nv))
    (q₁ : Fin N.a → ℕ) (q₂ : Fin a₂ → ℕ)
    (x : ∀ v, MultiOut (netProd N a₂ sees₂) (addFn q₁ q₂) v) :
    MultiConsistent (netProd N a₂ sees₂) (addFn q₁ q₂) x ↔
      MultiConsistent N q₁ (fun v => projOutLeft N a₂ sees₂ q₁ q₂ v (x v)) ∧
      MultiConsistent (netWithDemands N a₂ sees₂) q₂ (fun v => projOutRight N a₂ sees₂ q₁ q₂ v (x v)) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨fun i => ⟨(m (Fin.castAdd a₂ i)).val, by simpa using (m (Fin.castAdd a₂ i)).isLt⟩, fun v i => ?_⟩,
            ⟨fun i => ⟨(m (Fin.natAdd N.a i)).val, by simpa using (m (Fin.natAdd N.a i)).isLt⟩, fun v i => ?_⟩⟩
    · apply Fin.ext; simp only [projOutLeft]; exact congrArg Fin.val (hm v _)
    · apply Fin.ext; simp only [projOutRight]; exact congrArg Fin.val (hm v _)
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    let m : ∀ i : Fin (N.a + a₂), Fin (addFn q₁ q₂ i) := fun i =>
      if h : i.val < N.a then
        ⟨(m₁ ⟨i.val, h⟩).val, by simp [addFn, h]⟩
      else
        ⟨(m₂ ⟨i.val - N.a, by have := i.isLt; dsimp [netProd] at *; omega⟩).val, by simp [addFn, h]⟩
    refine ⟨m, fun v ⟨i, hi⟩ => ?_⟩
    by_cases hlt : i.val < N.a
    · let i₁ : Fin N.a := ⟨i.val, hlt⟩
      have hieq : i = Fin.castAdd a₂ i₁ := Fin.ext rfl
      have h1 : v ∈ N.sees i₁ := by
        have hi' : v ∈ (netProd N a₂ sees₂).sees (Fin.castAdd a₂ i₁) := hieq ▸ hi
        simpa [netProd] using hi'
      have h := hm₁ v ⟨i₁, h1⟩
      apply Fin.ext
      have hm_val : (m i).val = (m₁ i₁).val := by simp [m, hlt, i₁]
      rw [hm_val]
      have hx_eq : (x v ⟨i, hi⟩).val = (projOutLeft N a₂ sees₂ q₁ q₂ v (x v) ⟨i₁, h1⟩).val := by
        simp only [projOutLeft]; congr 1
      rw [hx_eq]
      exact congrArg Fin.val h
    · let i₂ : Fin a₂ := ⟨i.val - N.a, by have := i.isLt; dsimp [netProd] at *; omega⟩
      have hieq : i = Fin.natAdd N.a i₂ := Fin.ext (by simp [i₂]; omega)
      have h2 : v ∈ sees₂ i₂ := by
        have hi' : v ∈ (netProd N a₂ sees₂).sees (Fin.natAdd N.a i₂) := hieq ▸ hi
        simpa [netProd] using hi'
      have h := hm₂ v ⟨i₂, h2⟩
      apply Fin.ext
      have hm_val : (m i).val = (m₂ i₂).val := by simp [m, hlt, i₂]
      rw [hm_val]
      have hx_eq : (x v ⟨i, hi⟩).val = (projOutRight N a₂ sees₂ q₁ q₂ v (x v) ⟨i₂, h2⟩).val := by
        simp only [projOutRight]
        congr 2; exact Subtype.ext hieq
      rw [hx_eq]
      exact congrArg Fin.val h

/-- Lemma 3(1) (Product, heralded). -/
noncomputable def multiHeralded_prod {N : Net} {a₂ : ℕ} {sees₂ : Fin a₂ → Finset (Fin N.nv)}
    {q₁ : Fin N.a → ℕ} {q₂ : Fin a₂ → ℕ} {D₁ D₂ r₁ r₂ : ℕ}
    (H₁ : MultiHeralded N q₁ D₁ r₁)
    (H₂ : MultiHeralded (netWithDemands N a₂ sees₂) q₂ D₂ r₂) :
    MultiHeralded (netProd N a₂ sees₂) (addFn q₁ q₂) (D₁ * D₂) (r₁ * r₂) where
  M v x τ s :=
    H₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v x) (fun e => (finProdFinEquiv.symm (τ e)).1) (finProdFinEquiv.symm s).1 *
    H₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v x) (fun e => (finProdFinEquiv.symm (τ e)).2) (finProdFinEquiv.symm s).2
  nonneg v x τ s := mul_nonneg (H₁.nonneg _ _ _ _) (H₂.nonneg _ _ _ _)
  eq x := by
    classical
    have hdem : multiDemand (netProd N a₂ sees₂) (addFn q₁ q₂) x =
        multiDemand N q₁ (fun v => projOutLeft N a₂ sees₂ q₁ q₂ v (x v)) *
        multiDemand (netWithDemands N a₂ sees₂) q₂ (fun v => projOutRight N a₂ sees₂ q₁ q₂ v (x v)) := by
      unfold multiDemand
      rw [multiConsistent_prod_iff]
      split_ifs <;> simp_all
    rw [hdem, H₁.eq, H₂.eq]
    symm
    let eT : (Fin N.b → Fin (D₁ * D₂)) ≃ (Fin N.b → Fin D₁) × (Fin N.b → Fin D₂) :=
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl)]
    have hreidx : ∀ p : (Fin N.b → Fin D₁) × (Fin N.b → Fin D₂),
        (∑ s : Fin (r₁ * r₂),
          ∏ v : Fin N.nv,
            H₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).1)
              (finProdFinEquiv.symm s).1 *
            H₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).2)
              (finProdFinEquiv.symm s).2) =
        ∑ s : Fin r₁ × Fin r₂,
          ∏ v : Fin N.nv,
            H₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).1)
              (finProdFinEquiv.symm (finProdFinEquiv s)).1 *
            H₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).2)
              (finProdFinEquiv.symm (finProdFinEquiv s)).2 := fun p =>
      (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
    simp_rw [hreidx]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (t₁ : Fin N.b → Fin D₁) (t₂ : Fin N.b → Fin D₂) (s₁ : Fin r₁) (s₂ : Fin r₂),
        (∏ v : Fin N.nv,
          H₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
            (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm (t₁, t₂)) v e)).1)
            (finProdFinEquiv.symm (finProdFinEquiv (s₁, s₂))).1 *
          H₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
            (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm (t₁, t₂)) v e)).2)
            (finProdFinEquiv.symm (finProdFinEquiv (s₁, s₂))).2) =
        (∏ v : Fin N.nv, H₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v)) (N.localIn t₁ v) s₁) *
        (∏ v : Fin N.nv, H₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
          ((netWithDemands N a₂ sees₂).localIn t₂ v) s₂) := by
      intro t₁ t₂ s₁ s₂
      rw [Finset.prod_mul_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;>
        · congr 1
          · funext e; simp [eT, Net.localIn, netProd, netWithDemands]
          · simp
    simp_rw [hinner]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.sum_mul_sum]

theorem multiHeralded_prod_zeroOne {N : Net} {a₂ : ℕ} {sees₂ : Fin a₂ → Finset (Fin N.nv)}
    {q₁ : Fin N.a → ℕ} {q₂ : Fin a₂ → ℕ} {D₁ D₂ r₁ r₂ : ℕ}
    {H₁ : MultiHeralded N q₁ D₁ r₁} {H₂ : MultiHeralded (netWithDemands N a₂ sees₂) q₂ D₂ r₂}
    (h1 : MultiZeroOne H₁) (h2 : MultiZeroOne H₂) :
    MultiZeroOne (multiHeralded_prod H₁ H₂) := by
  intro v x τ s
  dsimp only [multiHeralded_prod]
  rcases h1 v _ _ _ with ha | ha <;> rcases h2 v _ _ _ with hb | hb
  · left; rw [ha, hb, zero_mul]
  · left; rw [ha, hb, zero_mul]
  · left; rw [ha, hb, mul_zero]
  · right; rw [ha, hb, one_mul]

/-- Lemma 3(1) (Product, signed). -/
noncomputable def multiSigned_prod {F : Type*} [Field F] {N : Net} {a₂ : ℕ}
    {sees₂ : Fin a₂ → Finset (Fin N.nv)} {q₁ : Fin N.a → ℕ} {q₂ : Fin a₂ → ℕ} {D₁ D₂ r₁ r₂ : ℕ}
    (S₁ : MultiSigned F N q₁ D₁ r₁)
    (S₂ : MultiSigned F (netWithDemands N a₂ sees₂) q₂ D₂ r₂) :
    MultiSigned F (netProd N a₂ sees₂) (addFn q₁ q₂) (D₁ * D₂) (r₁ * r₂) where
  M v x τ s :=
    S₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v x) (fun e => (finProdFinEquiv.symm (τ e)).1) (finProdFinEquiv.symm s).1 *
    S₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v x) (fun e => (finProdFinEquiv.symm (τ e)).2) (finProdFinEquiv.symm s).2
  eq x := by
    classical
    have hdem : (if MultiConsistent (netProd N a₂ sees₂) (addFn q₁ q₂) x then (1 : F) else 0) =
        (if MultiConsistent N q₁ (fun v => projOutLeft N a₂ sees₂ q₁ q₂ v (x v)) then (1 : F) else 0) *
        (if MultiConsistent (netWithDemands N a₂ sees₂) q₂ (fun v => projOutRight N a₂ sees₂ q₁ q₂ v (x v)) then (1 : F) else 0) := by
      rw [multiConsistent_prod_iff]
      split_ifs <;> simp_all
    rw [hdem, S₁.eq, S₂.eq]
    symm
    let eT : (Fin N.b → Fin (D₁ * D₂)) ≃ (Fin N.b → Fin D₁) × (Fin N.b → Fin D₂) :=
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl)]
    have hreidx : ∀ p : (Fin N.b → Fin D₁) × (Fin N.b → Fin D₂),
        (∑ s : Fin (r₁ * r₂),
          ∏ v : Fin N.nv,
            S₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).1)
              (finProdFinEquiv.symm s).1 *
            S₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).2)
              (finProdFinEquiv.symm s).2) =
        ∑ s : Fin r₁ × Fin r₂,
          ∏ v : Fin N.nv,
            S₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).1)
              (finProdFinEquiv.symm (finProdFinEquiv s)).1 *
            S₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
              (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm p) v e)).2)
              (finProdFinEquiv.symm (finProdFinEquiv s)).2 := fun p =>
      (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
    simp_rw [hreidx]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (t₁ : Fin N.b → Fin D₁) (t₂ : Fin N.b → Fin D₂) (s₁ : Fin r₁) (s₂ : Fin r₂),
        (∏ v : Fin N.nv,
          S₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v))
            (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm (t₁, t₂)) v e)).1)
            (finProdFinEquiv.symm (finProdFinEquiv (s₁, s₂))).1 *
          S₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
            (fun e => (finProdFinEquiv.symm ((netProd N a₂ sees₂).localIn (eT.symm (t₁, t₂)) v e)).2)
            (finProdFinEquiv.symm (finProdFinEquiv (s₁, s₂))).2) =
        (∏ v : Fin N.nv, S₁.M v (projOutLeft N a₂ sees₂ q₁ q₂ v (x v)) (N.localIn t₁ v) s₁) *
        (∏ v : Fin N.nv, S₂.M v (projOutRight N a₂ sees₂ q₁ q₂ v (x v))
          ((netWithDemands N a₂ sees₂).localIn t₂ v) s₂) := by
      intro t₁ t₂ s₁ s₂
      rw [Finset.prod_mul_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;>
        · congr 1
          · funext e; simp [eT, Net.localIn, netProd, netWithDemands]
          · simp
    simp_rw [hinner]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.sum_mul_sum]

/-! ### Operation 2: Shrinking -/

private lemma multiConsistent_shrink_iff {N : Net} {q q' : Fin N.a → ℕ}
    (hq : ∀ i, q' i ≤ q i) (hcov : ∀ i, (N.sees i).Nonempty)
    (x : ∀ v, MultiOut N q' v) :
    MultiConsistent N q' x ↔
      MultiConsistent N q (fun v i => Fin.castLE (hq i.1) (x v i)) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fun i => Fin.castLE (hq i) (m i), fun v i => by simp [hm v i]⟩
  · rintro ⟨m, hm⟩
    have hlt : ∀ i, (m i).val < q' i := by
      intro i
      obtain ⟨v, hv⟩ := hcov i
      have := congrArg Fin.val (hm v ⟨i, hv⟩)
      simp at this
      rw [← this]
      exact (x v ⟨i, hv⟩).isLt
    refine ⟨fun i => ⟨(m i).val, hlt i⟩, fun v i => ?_⟩
    apply Fin.ext
    have := congrArg Fin.val (hm v i)
    simpa using this

/-- Lemma 3(2) (Shrinking, heralded). -/
def multiHeralded_shrink {N : Net} {q q' : Fin N.a → ℕ} {D r : ℕ}
    (hq : ∀ i, q' i ≤ q i) (hcov : ∀ i, (N.sees i).Nonempty)
    (H : MultiHeralded N q D r) : MultiHeralded N q' D r where
  M v x τ s := H.M v (fun i => Fin.castLE (hq i.1) (x i)) τ s
  nonneg v x τ s := H.nonneg _ _ _ _
  eq x := by
    classical
    have hdem : multiDemand N q' x = multiDemand N q (fun v i => Fin.castLE (hq i.1) (x v i)) := by
      unfold multiDemand; rw [multiConsistent_shrink_iff hq hcov x]
    rw [hdem, H.eq]

theorem multiHeralded_shrink_zeroOne {N : Net} {q q' : Fin N.a → ℕ} {D r : ℕ}
    (hq : ∀ i, q' i ≤ q i) (hcov : ∀ i, (N.sees i).Nonempty)
    {H : MultiHeralded N q D r} (h01 : MultiZeroOne H) :
    MultiZeroOne (multiHeralded_shrink hq hcov H) :=
  fun v x τ s => h01 v _ τ s

/-- Lemma 3(2) (Shrinking, signed). -/
def multiSigned_shrink {F : Type*} [Field F] {N : Net} {q q' : Fin N.a → ℕ} {D r : ℕ}
    (hq : ∀ i, q' i ≤ q i) (hcov : ∀ i, (N.sees i).Nonempty)
    (S : MultiSigned F N q D r) : MultiSigned F N q' D r where
  M v x τ s := S.M v (fun i => Fin.castLE (hq i.1) (x i)) τ s
  eq x := by
    classical
    have hdem : (if MultiConsistent N q' x then (1 : F) else 0) =
        (if MultiConsistent N q (fun v i => Fin.castLE (hq i.1) (x v i)) then (1 : F) else 0) := by
      rw [multiConsistent_shrink_iff hq hcov x]
    convert hdem.trans (S.eq (fun v i => Fin.castLE (hq i.1) (x v i)))

/-! ### Operation 3: Padding -/

/-- Lemma 3(3) (Padding, heralded). Requires `0 < N.nv` so catalyst values are seen by some node. -/
noncomputable def multiHeralded_pad {N : Net} {q : Fin N.a → ℕ} {D D' r r' : ℕ}
    (hD : D ≤ D') (hr : r ≤ r') (hnv : 0 < N.nv)
    (H : MultiHeralded N q D r) : MultiHeralded N q D' r' where
  M v x τ s := by
    classical
    exact if h : (∀ e : N.Inc v, (τ e).val < D) ∧ s.val < r then
      H.M v x (fun e => ⟨(τ e).val, h.1 e⟩) ⟨s.val, h.2⟩
    else 0
  nonneg v x τ s := by
    classical
    split_ifs with h
    · exact H.nonneg _ _ _ _
    · exact le_rfl
  eq x := by
    classical
    rw [H.eq x]
    -- Restrict the outer sum to t with ∀ e, (t e).val < D and s with s.val < r
    have hprod : ∀ (t : Fin N.b → Fin D') (s : Fin r'),
        (∏ v : Fin N.nv,
          if h : (∀ e : N.Inc v, (N.localIn t v e).val < D) ∧ s.val < r then
            H.M v (x v) (fun e => ⟨(N.localIn t v e).val, h.1 e⟩) ⟨s.val, h.2⟩
          else 0) =
        if h : (∀ e : Fin N.b, (t e).val < D) ∧ s.val < r then
          ∏ v : Fin N.nv, H.M v (x v) (N.localIn (fun e => ⟨(t e).val, h.1 e⟩) v) ⟨s.val, h.2⟩
        else 0 := by
      intro t s
      by_cases h : (∀ e : Fin N.b, (t e).val < D) ∧ s.val < r
      · rw [dif_pos h]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hv : (∀ e : N.Inc v, (N.localIn t v e).val < D) ∧ s.val < r :=
          ⟨fun e => h.1 e.1, h.2⟩
        rw [dif_pos hv]; rfl
      · rw [dif_neg h]
        by_cases hs : s.val < r
        · have he : ∃ e : Fin N.b, ¬ (t e).val < D := by
            by_contra hall; push_neg at hall; exact h ⟨hall, hs⟩
          obtain ⟨e, he⟩ := he
          refine Finset.prod_eq_zero (mem_univ (N.src e)) ?_
          rw [dif_neg]
          intro hv; exact he (hv.1 ⟨e, Or.inl rfl⟩)
        · refine Finset.prod_eq_zero (mem_univ ⟨0, hnv⟩) ?_
          rw [dif_neg]; intro hv; exact hs hv.2
    simp_rw [hprod]
    symm
    -- Reindex the nonzero terms via `t ↦ Fin.castLE hD ∘ t` and `s ↦ Fin.castLE hr s`
    let embT : (Fin N.b → Fin D) → (Fin N.b → Fin D') := fun t e => Fin.castLE hD (t e)
    let embS : Fin r → Fin r' := Fin.castLE hr
    have hembT_inj : Function.Injective embT := fun t₁ t₂ h => funext fun e =>
      Fin.ext (by simpa [embT] using congrArg Fin.val (congrFun h e))
    have hembS_inj : Function.Injective embS := fun s₁ s₂ h =>
      Fin.ext (by simpa [embS] using congrArg Fin.val h)
    rw [← Finset.sum_subset (subset_univ (univ.image embT))]
    · rw [Finset.sum_image (g := embT) (by intro a _ b _ h; exact hembT_inj h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_subset (subset_univ (univ.image embS))]
      · rw [Finset.sum_image (g := embS) (by intro a _ b _ h; exact hembS_inj h)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : (∀ e : Fin N.b, (embT t e).val < D) ∧ (embS s).val < r :=
          ⟨fun e => (t e).isLt, s.isLt⟩
        rw [dif_pos h]; rfl
      · intro s' _ hs'
        rw [dif_neg]
        intro h
        exact hs' (mem_image.2 ⟨⟨s'.val, h.2⟩, mem_univ _, Fin.ext rfl⟩)
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [dif_neg]
      intro h
      exact ht' (mem_image.2 ⟨fun e => ⟨(t' e).val, h.1 e⟩, mem_univ _, funext fun e => Fin.ext rfl⟩)

theorem multiHeralded_pad_zeroOne {N : Net} {q : Fin N.a → ℕ} {D D' r r' : ℕ}
    (hD : D ≤ D') (hr : r ≤ r') (hnv : 0 < N.nv)
    {H : MultiHeralded N q D r} (h01 : MultiZeroOne H) :
    MultiZeroOne (multiHeralded_pad hD hr hnv H) := by
  intro v x τ s
  dsimp only [multiHeralded_pad]
  split_ifs with h
  · exact h01 v x _ _
  · exact Or.inl rfl

/-- Lemma 3(3) (Padding, signed). -/
noncomputable def multiSigned_pad {F : Type*} [Field F] {N : Net} {q : Fin N.a → ℕ} {D D' r r' : ℕ}
    (hD : D ≤ D') (hr : r ≤ r') (hnv : 0 < N.nv)
    (S : MultiSigned F N q D r) : MultiSigned F N q D' r' where
  M v x τ s := by
    classical
    exact if h : (∀ e : N.Inc v, (τ e).val < D) ∧ s.val < r then
      S.M v x (fun e => ⟨(τ e).val, h.1 e⟩) ⟨s.val, h.2⟩
    else 0
  eq x := by
    classical
    convert S.eq x using 1
    have hprod : ∀ (t : Fin N.b → Fin D') (s : Fin r'),
        (∏ v : Fin N.nv,
          if h : (∀ e : N.Inc v, (N.localIn t v e).val < D) ∧ s.val < r then
            S.M v (x v) (fun e => ⟨(N.localIn t v e).val, h.1 e⟩) ⟨s.val, h.2⟩
          else 0) =
        if h : (∀ e : Fin N.b, (t e).val < D) ∧ s.val < r then
          ∏ v : Fin N.nv, S.M v (x v) (N.localIn (fun e => ⟨(t e).val, h.1 e⟩) v) ⟨s.val, h.2⟩
        else 0 := by
      intro t s
      by_cases h : (∀ e : Fin N.b, (t e).val < D) ∧ s.val < r
      · rw [dif_pos h]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hv : (∀ e : N.Inc v, (N.localIn t v e).val < D) ∧ s.val < r :=
          ⟨fun e => h.1 e.1, h.2⟩
        rw [dif_pos hv]; rfl
      · rw [dif_neg h]
        by_cases hs : s.val < r
        · have he : ∃ e : Fin N.b, ¬ (t e).val < D := by
            by_contra hall; push_neg at hall; exact h ⟨hall, hs⟩
          obtain ⟨e, he⟩ := he
          refine Finset.prod_eq_zero (mem_univ (N.src e)) ?_
          rw [dif_neg]
          intro hv; exact he (hv.1 ⟨e, Or.inl rfl⟩)
        · refine Finset.prod_eq_zero (mem_univ ⟨0, hnv⟩) ?_
          rw [dif_neg]; intro hv; exact hs hv.2
    simp_rw [hprod]
    let embT : (Fin N.b → Fin D) → (Fin N.b → Fin D') := fun t e => Fin.castLE hD (t e)
    let embS : Fin r → Fin r' := Fin.castLE hr
    have hembT_inj : Function.Injective embT := fun t₁ t₂ h => funext fun e =>
      Fin.ext (by simpa [embT] using congrArg Fin.val (congrFun h e))
    have hembS_inj : Function.Injective embS := fun s₁ s₂ h =>
      Fin.ext (by simpa [embS] using congrArg Fin.val h)
    symm
    rw [← Finset.sum_subset (subset_univ (univ.image embT))]
    · rw [Finset.sum_image (g := embT) (by intro a _ b _ h; exact hembT_inj h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_subset (subset_univ (univ.image embS))]
      · rw [Finset.sum_image (g := embS) (by intro a _ b _ h; exact hembS_inj h)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : (∀ e : Fin N.b, (embT t e).val < D) ∧ (embS s).val < r :=
          ⟨fun e => (t e).isLt, s.isLt⟩
        rw [dif_pos h]; rfl
      · intro s' _ hs'
        rw [dif_neg]
        intro h
        exact hs' (mem_image.2 ⟨⟨s'.val, h.2⟩, mem_univ _, Fin.ext rfl⟩)
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [dif_neg]
      intro h
      exact ht' (mem_image.2 ⟨fun e => ⟨(t' e).val, h.1 e⟩, mem_univ _, funext fun e => Fin.ext rfl⟩)

/-! ### Operation 4: Forgetting -/

/-- Network obtained by removing `v₀` from the support `N.sees i₀`. -/
abbrev netForget (N : Net) (i₀ : Fin N.a) (v₀ : Fin N.nv) : Net where
  nv := N.nv
  b := N.b
  a := N.a
  src := N.src
  dst := N.dst
  sees := fun i => if i = i₀ then (N.sees i₀).erase v₀ else N.sees i

private def extOut {N : Net} {q : Fin N.a → ℕ} (i₀ : Fin N.a) (v₀ : Fin N.nv)
    (v : Fin N.nv) (x : MultiOut (netForget N i₀ v₀) q v) (val : Fin (q i₀)) : MultiOut N q v :=
  fun ⟨i, hi⟩ =>
    if h : i = i₀ ∧ v = v₀ then Fin.cast (congrArg q h.1.symm) val
    else x ⟨i, by
      simp only [netForget]
      split_ifs with hi0
      · subst hi0
        exact mem_erase.2 ⟨fun hv => h ⟨rfl, hv⟩, hi⟩
      · exact hi⟩

private lemma extOut_ne {N : Net} {q : Fin N.a → ℕ} (i₀ : Fin N.a) (v₀ : Fin N.nv)
    {v : Fin N.nv} (hv : v ≠ v₀) (x : MultiOut (netForget N i₀ v₀) q v) (val₁ val₂ : Fin (q i₀)) :
    extOut i₀ v₀ v x val₁ = extOut i₀ v₀ v x val₂ := by
  funext ⟨i, hi⟩
  simp [extOut, hv]

/-- Lemma 3(4) (Forgetting, heralded). -/
noncomputable def multiHeralded_forget {N : Net} {q : Fin N.a → ℕ} {D r : ℕ}
    (i₀ : Fin N.a) (v₀ : Fin N.nv) (hv₀ : v₀ ∈ N.sees i₀)
    (hne : ((N.sees i₀).erase v₀).Nonempty)
    (H : MultiHeralded N q D r) : MultiHeralded (netForget N i₀ v₀) q D r where
  M v x τ s := by
    classical
    exact if hv : v = v₀ then ∑ val : Fin (q i₀), H.M v (extOut i₀ v₀ v x val) τ s
      else H.M v (fun ⟨i, hi⟩ => x ⟨i, by
        simp only [netForget]; split_ifs with h
        · subst h; exact mem_erase.2 ⟨hv, hi⟩
        · exact hi⟩) τ s
  nonneg v x τ s := by
    classical
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => H.nonneg _ _ _ _
    · exact H.nonneg _ _ _ _
  eq x := by
    classical
    -- Pull the sum over `val : Fin (q i₀)` out of the product at `v = v₀`
    have hsum : multiDemand (netForget N i₀ v₀) q x =
        ∑ val : Fin (q i₀), multiDemand N q (fun v => extOut i₀ v₀ v (x v) val) := by
      -- Prove inline using hv₀
      unfold multiDemand
      by_cases hc : MultiConsistent (netForget N i₀ v₀) q x
      · rw [if_pos hc]
        obtain ⟨m, hm⟩ := hc
        obtain ⟨w, hw⟩ := hne
        have hw_ne : w ≠ v₀ := (mem_erase.1 hw).1
        have hw_mem : w ∈ (netForget N i₀ v₀).sees i₀ := by
          show w ∈ if i₀ = i₀ then (N.sees i₀).erase v₀ else N.sees i₀
          rw [if_pos rfl]; exact hw
        rw [Finset.sum_eq_single (m i₀)]
        · rw [if_pos]
          refine ⟨m, fun v ⟨i, hi⟩ => ?_⟩
          simp only [extOut]; split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rfl
          · exact hm v _
        · intro val _ hval
          rw [if_neg]
          rintro ⟨m', hm'⟩
          have h1 := hm' w ⟨i₀, (mem_erase.1 hw).2⟩
          have h2 := hm w ⟨i₀, hw_mem⟩
          have h3 := hm' v₀ ⟨i₀, hv₀⟩
          simp only [extOut, hw_ne, and_false, ↓reduceDIte] at h1
          simp only [extOut, and_self, ↓reduceDIte, Fin.cast_refl] at h3
          exact hval (h3.trans (h1.symm.trans h2))
        · intro h; exact absurd (mem_univ _) h
      · rw [if_neg hc]; symm
        refine Finset.sum_eq_zero fun val _ => ?_
        rw [if_neg]
        rintro ⟨m, hm⟩
        apply hc
        refine ⟨m, fun v ⟨i, hi⟩ => ?_⟩
        have hi' : v ∈ N.sees i := by
          simp only [netForget] at hi; split_ifs at hi with h
          · rw [h]; exact (mem_erase.1 hi).2
          · exact hi
        have hnot : ¬ (i = i₀ ∧ v = v₀) := by
          intro h; rcases h with ⟨hi0, hv0⟩
          have h1 : v ∈ (netForget N i₀ v₀).sees i₀ := hi0 ▸ hi
          simp only [netForget, ↓reduceIte] at h1
          exact (mem_erase.1 h1).1 hv0
        have := hm v ⟨i, hi'⟩
        simp only [extOut] at this
        rw [dif_neg hnot] at this
        exact this
    rw [hsum]
    simp_rw [H.eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    symm
    change (∏ v : Fin N.nv, _) = _
    have hprod_split : ∀ (f : Fin N.nv → ℝ), ∏ v : Fin N.nv, f v = f v₀ * ∏ v ∈ univ.erase v₀, f v :=
      fun f => (Finset.mul_prod_erase univ f (mem_univ v₀)).symm
    rw [hprod_split]
    simp only [↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun val _ => ?_
    rw [hprod_split]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvne : v ≠ v₀ := (mem_erase.1 hv).1
    rw [dif_neg hvne]
    congr 1
    funext ⟨i, hi⟩
    simp [extOut, hvne]

theorem multiHeralded_forget_zeroOne {N : Net} {q : Fin N.a → ℕ} {D r : ℕ}
    (i₀ : Fin N.a) (v₀ : Fin N.nv) (hv₀ : v₀ ∈ N.sees i₀)
    (hne : ((N.sees i₀).erase v₀).Nonempty)
    {H : MultiHeralded N q D r} (h01 : MultiZeroOne H) (hamo : AtMostOneOutput H) :
    MultiZeroOne (multiHeralded_forget i₀ v₀ hv₀ hne H) := by
  classical
  intro v x τ s
  dsimp only [multiHeralded_forget]
  split_ifs with hv
  · by_cases hex : ∃ val : Fin (q i₀), H.M v (extOut i₀ v₀ v x val) τ s ≠ 0
    · obtain ⟨val₀, hval₀⟩ := hex
      right
      rw [Finset.sum_eq_single val₀]
      · exact (h01 v _ τ s).resolve_left hval₀
      · intro val _ hne_val
        by_contra hnz
        have heq := hamo v τ s _ _ hnz hval₀
        have := congrFun heq ⟨i₀, hv ▸ hv₀⟩
        simp only [extOut, hv, and_self, ↓reduceDIte, cast_eq] at this
        exact hne_val this
      · intro h; exact absurd (mem_univ _) h
    · push_neg at hex
      left
      exact Finset.sum_eq_zero fun val _ => hex val
  · exact h01 v _ τ s

/-- Lemma 3(4) (Forgetting, signed). -/
noncomputable def multiSigned_forget {F : Type*} [Field F] {N : Net} {q : Fin N.a → ℕ} {D r : ℕ}
    (i₀ : Fin N.a) (v₀ : Fin N.nv) (hv₀ : v₀ ∈ N.sees i₀)
    (hne : ((N.sees i₀).erase v₀).Nonempty)
    (S : MultiSigned F N q D r) : MultiSigned F (netForget N i₀ v₀) q D r where
  M v x τ s := by
    classical
    exact if hv : v = v₀ then ∑ val : Fin (q i₀), S.M v (extOut i₀ v₀ v x val) τ s
      else S.M v (fun ⟨i, hi⟩ => x ⟨i, by
        simp only [netForget]; split_ifs with h
        · subst h; exact mem_erase.2 ⟨hv, hi⟩
        · exact hi⟩) τ s
  eq x := by
    classical
    have hsum : (if MultiConsistent (netForget N i₀ v₀) q x then (1 : F) else 0) =
        ∑ val : Fin (q i₀), if MultiConsistent N q (fun v => extOut i₀ v₀ v (x v) val) then (1 : F) else 0 := by
      by_cases hc : MultiConsistent (netForget N i₀ v₀) q x
      · rw [if_pos hc]
        obtain ⟨m, hm⟩ := hc
        obtain ⟨w, hw⟩ := hne
        have hw_ne : w ≠ v₀ := (mem_erase.1 hw).1
        have hw_mem : w ∈ (netForget N i₀ v₀).sees i₀ := by
          show w ∈ if i₀ = i₀ then (N.sees i₀).erase v₀ else N.sees i₀
          rw [if_pos rfl]; exact hw
        rw [Finset.sum_eq_single (m i₀)]
        · rw [if_pos]
          refine ⟨m, fun v ⟨i, hi⟩ => ?_⟩
          simp only [extOut]; split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rfl
          · exact hm v _
        · intro val _ hval
          rw [if_neg]
          rintro ⟨m', hm'⟩
          have h1 := hm' w ⟨i₀, (mem_erase.1 hw).2⟩
          have h2 := hm w ⟨i₀, hw_mem⟩
          have h3 := hm' v₀ ⟨i₀, hv₀⟩
          simp only [extOut, hw_ne, and_false, ↓reduceDIte] at h1
          simp only [extOut, and_self, ↓reduceDIte, Fin.cast_refl] at h3
          exact hval (h3.trans (h1.symm.trans h2))
        · intro h; exact absurd (mem_univ _) h
      · rw [if_neg hc]; symm
        refine Finset.sum_eq_zero fun val _ => ?_
        rw [if_neg]
        rintro ⟨m, hm⟩
        apply hc
        refine ⟨m, fun v ⟨i, hi⟩ => ?_⟩
        have hi' : v ∈ N.sees i := by
          simp only [netForget] at hi; split_ifs at hi with h
          · rw [h]; exact (mem_erase.1 hi).2
          · exact hi
        have hnot : ¬ (i = i₀ ∧ v = v₀) := by
          intro h; rcases h with ⟨hi0, hv0⟩
          have h1 : v ∈ (netForget N i₀ v₀).sees i₀ := hi0 ▸ hi
          simp only [netForget, ↓reduceIte] at h1
          exact (mem_erase.1 h1).1 hv0
        have := hm v ⟨i, hi'⟩
        simp only [extOut] at this
        rw [dif_neg hnot] at this
        exact this
    rw [hsum]
    simp_rw [S.eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    symm
    change (∏ v : Fin N.nv, _) = _
    have hprod_split : ∀ (f : Fin N.nv → F), ∏ v : Fin N.nv, f v = f v₀ * ∏ v ∈ univ.erase v₀, f v :=
      fun f => (Finset.mul_prod_erase univ f (mem_univ v₀)).symm
    rw [hprod_split]
    simp only [↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun val _ => ?_
    rw [hprod_split]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvne : v ≠ v₀ := (mem_erase.1 hv).1
    rw [dif_neg hvne]
    congr 1
    funext ⟨i, hi⟩
    simp [extOut, hvne]

/-! ### Operation 5: Regrouping (general local bijection preserving consistency) -/

/-- Lemma 3(5) (Regrouping, heralded): any family of local bijections between output alphabets
that preserves global consistency transforms a heralded restriction into a heralded restriction.
This subsumes merging two messages with equal support into one of product alphabet, splitting one
message into two, and permuting/reindexing messages. -/
def multiHeralded_regroup {N : Net} {a' : ℕ} {sees' : Fin a' → Finset (Fin N.nv)}
    {q : Fin N.a → ℕ} {q' : Fin a' → ℕ} {D r : ℕ}
    (eOut : ∀ v : Fin N.nv, MultiOut (netWithDemands N a' sees') q' v ≃ MultiOut N q v)
    (hcons : ∀ x : (∀ v, MultiOut (netWithDemands N a' sees') q' v),
      MultiConsistent (netWithDemands N a' sees') q' x ↔
      MultiConsistent N q (fun v => eOut v (x v)))
    (H : MultiHeralded N q D r) :
    MultiHeralded (netWithDemands N a' sees') q' D r where
  M v x τ s := H.M v (eOut v x) τ s
  nonneg v x τ s := H.nonneg _ _ _ _
  eq x := by
    classical
    have hdem : multiDemand (netWithDemands N a' sees') q' x =
        multiDemand N q (fun v => eOut v (x v)) := by
      unfold multiDemand; rw [hcons x]
    rw [hdem]
    exact H.eq (fun v => eOut v (x v))

theorem multiHeralded_regroup_zeroOne {N : Net} {a' : ℕ} {sees' : Fin a' → Finset (Fin N.nv)}
    {q : Fin N.a → ℕ} {q' : Fin a' → ℕ} {D r : ℕ}
    (eOut : ∀ v : Fin N.nv, MultiOut (netWithDemands N a' sees') q' v ≃ MultiOut N q v)
    (hcons : ∀ x : (∀ v, MultiOut (netWithDemands N a' sees') q' v),
      MultiConsistent (netWithDemands N a' sees') q' x ↔
      MultiConsistent N q (fun v => eOut v (x v)))
    {H : MultiHeralded N q D r} (h01 : MultiZeroOne H) :
    MultiZeroOne (multiHeralded_regroup eOut hcons H) :=
  fun v x τ s => h01 v _ τ s

/-- Lemma 3(5) (Regrouping, signed). -/
def multiSigned_regroup {F : Type*} [Field F] {N : Net} {a' : ℕ}
    {sees' : Fin a' → Finset (Fin N.nv)} {q : Fin N.a → ℕ} {q' : Fin a' → ℕ} {D r : ℕ}
    (eOut : ∀ v : Fin N.nv, MultiOut (netWithDemands N a' sees') q' v ≃ MultiOut N q v)
    (hcons : ∀ x : (∀ v, MultiOut (netWithDemands N a' sees') q' v),
      MultiConsistent (netWithDemands N a' sees') q' x ↔
      MultiConsistent N q (fun v => eOut v (x v)))
    (S : MultiSigned F N q D r) :
    MultiSigned F (netWithDemands N a' sees') q' D r where
  M v x τ s := S.M v (eOut v x) τ s
  eq x := by
    classical
    have hdem : (if MultiConsistent (netWithDemands N a' sees') q' x then (1 : F) else 0) =
        (if MultiConsistent N q (fun v => eOut v (x v)) then (1 : F) else 0) := by
      rw [hcons x]
    rw [hdem]
    exact S.eq (fun v => eOut v (x v))

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Ops
