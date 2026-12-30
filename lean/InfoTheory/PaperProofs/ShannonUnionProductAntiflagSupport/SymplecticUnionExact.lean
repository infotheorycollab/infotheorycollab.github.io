import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.SymplecticMixedProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exact union capacity for disjoint copies of powers of `Σ_mᶜ` and `Σ_m`
(equation (10) of Section IV):
for `m ≥ 2` and `k, l, p ≥ 1`, putting `G = k · Σ_mᶜ^{⊠ p}`, `H = l · Σ_m`, `s = k · a^p`,
we have `Θ(G) = s`, `Θ(H) = l b`, `Θ(G ⊠ H) = s l c`, and
`Θ(G ⊔ H) = min_{b ≤ τ ≤ c} (s · (c / τ)^p + l · τ)`. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known Filter
open scoped Topology

section CopyUnion

variable {V W : Type} [Fintype V] [Fintype W]

/-- Disjoint union of `k` copies of `F`, modeled as `⊥_k ⊠ F`. -/
def copyUnion (k : ℕ) {A : Type*} (F : SimpleGraph A) : SimpleGraph (Fin k × A) :=
  strongProd (⊥ : SimpleGraph (Fin k)) F

lemma copyUnion_adj_iff (k : ℕ) {A : Type*} (F : SimpleGraph A) (x y : Fin k × A) :
    (copyUnion k F).Adj x y ↔ x.1 = y.1 ∧ F.Adj x.2 y.2 := by
  constructor
  · intro h
    have h1 : x.1 = y.1 := h.2.1.resolve_right (by simp)
    refine ⟨h1, h.2.2.resolve_left fun h2 => h.1 (Prod.ext h1 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun he => h2.ne (congrArg Prod.snd he), Or.inl h1, Or.inr h2⟩

def copyUnion_congr (k : ℕ) {A B : Type*} {F : SimpleGraph A} {F' : SimpleGraph B}
    (e : F ≃g F') : copyUnion k F ≃g copyUnion k F' := by
  refine ⟨Equiv.prodCongr (Equiv.refl (Fin k)) e.toEquiv, fun {x y} => ?_⟩
  simp only [copyUnion_adj_iff, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply]
  exact and_congr_right fun _ => e.map_rel_iff

theorem indepNumber_copyUnion (k : ℕ) (F : SimpleGraph V) :
    indepNumber (copyUnion k F) = k * indepNumber F := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (copyUnion k F)
    rw [← hSc]
    have hpart : S.card = ∑ i : Fin k, (S.filter (fun x => x.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    calc ∑ i : Fin k, (S.filter (fun x => x.1 = i)).card
        ≤ ∑ _i : Fin k, indepNumber F := by
          refine Finset.sum_le_sum fun i _ => ?_
          let Fi := S.filter (fun x => x.1 = i)
          have hinj : Set.InjOn Prod.snd (Fi : Set (Fin k × V)) := by
            intro x hx y hy h2
            simp only [Finset.mem_coe, Fi, Finset.mem_filter] at hx hy
            exact Prod.ext (hx.2.trans hy.2.symm) h2
          have hind : IsIndepSet F (Fi.image Prod.snd) := by
            intro u hu v hv ha
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
            simp only [Fi, Finset.mem_filter] at hx hy
            exact hS x hx.1 y hy.1 ((copyUnion_adj_iff k F x y).2 ⟨hx.2.trans hy.2.symm, ha⟩)
          rw [← Finset.card_image_of_injOn hinj]
          exact card_le_indepNumber hind
      _ = k * indepNumber F := by simp
  · obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber F
    rw [← hSc]
    have hcard : ((Finset.univ : Finset (Fin k)) ×ˢ S).card = k * S.card := by
      simp
    rw [← hcard]
    refine card_le_indepNumber fun x hx y hy ha => ?_
    rw [copyUnion_adj_iff] at ha
    exact hS x.2 (Finset.mem_product.mp hx).2 y.2 (Finset.mem_product.mp hy).2 ha.2

def copyUnion_strongProd_copyUnion_iso (k l : ℕ) {A B : Type*}
    (F : SimpleGraph A) (F' : SimpleGraph B) :
    strongProd (copyUnion k F) (copyUnion l F') ≃g copyUnion (k * l) (strongProd F F') := by
  let f : Fin k × Fin l ≃ Fin (k * l) := finProdFinEquiv
  let e : (Fin k × A) × (Fin l × B) ≃ Fin (k * l) × (A × B) :=
    ⟨fun x => (f (x.1.1, x.2.1), (x.1.2, x.2.2)),
      fun y => (((f.symm y.1).1, y.2.1), ((f.symm y.1).2, y.2.2)),
      fun x => by ext <;> simp [f],
      fun y => by
        refine Prod.ext ?_ rfl
        exact f.apply_symm_apply y.1⟩
  refine ⟨e, fun {x y} => ?_⟩
  constructor
  · intro h
    rw [copyUnion_adj_iff] at h
    have hf : (x.1.1, x.2.1) = (y.1.1, y.2.1) := f.injective h.1
    have h1 : x.1.1 = y.1.1 := congrArg (Prod.fst : Fin k × Fin l → Fin k) hf
    have h2 : x.2.1 = y.2.1 := congrArg (Prod.snd : Fin k × Fin l → Fin l) hf
    refine ⟨fun he => h.2.1 (by simp [he]), ?_, ?_⟩
    · rcases h.2.2.1 with hv | hv
      · exact Or.inl (Prod.ext h1 hv)
      · exact Or.inr ((copyUnion_adj_iff k F x.1 y.1).2 ⟨h1, hv⟩)
    · rcases h.2.2.2 with hw | hw
      · exact Or.inl (Prod.ext h2 hw)
      · exact Or.inr ((copyUnion_adj_iff l F' x.2 y.2).2 ⟨h2, hw⟩)
  · intro h
    rw [copyUnion_adj_iff]
    have h1 : x.1.1 = y.1.1 := by
      rcases h.2.1 with hx | hx
      · exact congrArg (Prod.fst : Fin k × A → Fin k) hx
      · exact ((copyUnion_adj_iff k F x.1 y.1).1 hx).1
    have h2 : x.2.1 = y.2.1 := by
      rcases h.2.2 with hy | hy
      · exact congrArg (Prod.fst : Fin l × B → Fin l) hy
      · exact ((copyUnion_adj_iff l F' x.2 y.2).1 hy).1
    refine ⟨congrArg f (Prod.ext h1 h2),
      fun he => h.1 (Prod.ext (Prod.ext h1 (congrArg (Prod.fst : A × B → A) he))
        (Prod.ext h2 (congrArg (Prod.snd : A × B → B) he))),
      ?_, ?_⟩
    · rcases h.2.1 with hx | hx
      · exact Or.inl (congrArg (Prod.snd : Fin k × A → A) hx)
      · exact Or.inr ((copyUnion_adj_iff k F x.1 y.1).1 hx).2
    · rcases h.2.2 with hy | hy
      · exact Or.inl (congrArg (Prod.snd : Fin l × B → B) hy)
      · exact Or.inr ((copyUnion_adj_iff l F' x.2 y.2).1 hy).2

def strongPower_copyUnion_iso (k r : ℕ) {A : Type*} (F : SimpleGraph A) :
    strongPower (copyUnion k F) r ≃g copyUnion (k ^ r) (strongPower F r) := by
  let f : (Fin r → Fin k) ≃ Fin (k ^ r) := finFunctionFinEquiv
  let e : (Fin r → Fin k × A) ≃ Fin (k ^ r) × (Fin r → A) :=
    ⟨fun x => (f (fun t => (x t).1), fun t => (x t).2),
      fun y t => (f.symm y.1 t, y.2 t),
      fun x => by ext t <;> simp [f],
      fun y => by
        refine Prod.ext ?_ rfl
        exact f.apply_symm_apply y.1⟩
  refine ⟨e, fun {x y} => ?_⟩
  constructor
  · intro h
    rw [copyUnion_adj_iff] at h
    have h1 : (fun t => (x t).1) = (fun t => (y t).1) := f.injective h.1
    refine ⟨fun he => h.2.1 (by ext t; exact congrArg Prod.snd (congrFun he t)), fun t => ?_⟩
    have ht1 : (x t).1 = (y t).1 := congrFun h1 t
    rcases h.2.2 t with ht2 | ht2
    · exact Or.inl (Prod.ext ht1 ht2)
    · exact Or.inr ((copyUnion_adj_iff k F (x t) (y t)).2 ⟨ht1, ht2⟩)
  · intro h
    rw [copyUnion_adj_iff]
    have h1 : ∀ t, (x t).1 = (y t).1 := fun t => by
      rcases h.2 t with ht | ht
      · exact congrArg Prod.fst ht
      · exact ((copyUnion_adj_iff k F (x t) (y t)).1 ht).1
    refine ⟨congrArg f (funext h1), fun he => h.1 (funext fun t => Prod.ext (h1 t) (congrFun he t)),
      fun t => ?_⟩
    rcases h.2 t with ht | ht
    · exact Or.inl (congrArg Prod.snd ht)
    · exact Or.inr ((copyUnion_adj_iff k F (x t) (y t)).1 ht).2

theorem shannonCapacity_copyUnion [Nonempty V] {k : ℕ} (hk : 1 ≤ k) (F : SimpleGraph V) :
    shannonCapacity (copyUnion k F) = (k : ℝ) * shannonCapacity F := by
  have : Nonempty (Fin k × V) := ⟨(⟨0, hk⟩, Classical.choice ‹Nonempty V›)⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hF0 : 0 ≤ shannonCapacity F := shannonCapacity_nonneg F
  have hc0 : 0 ≤ shannonCapacity (copyUnion k F) := shannonCapacity_nonneg (copyUnion k F)
  apply le_antisymm
  · apply capacity_le_of_power_bound (copyUnion k F) (mul_nonneg hkpos.le hF0)
    intro r _
    rw [family_indep_relabel (strongPower_copyUnion_iso k r F), indepNumber_copyUnion,
      Nat.cast_mul, Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow F r) (by positivity)
  · suffices h : shannonCapacity F ≤ shannonCapacity (copyUnion k F) / k by
      rw [mul_comm]; exact (le_div_iff₀ hkpos).1 h
    apply (shannonCapacity_le_iff F).2
    intro r hr
    have hpow : (k : ℝ) ^ r * (indepNumber (strongPower F r) : ℝ) ≤
        shannonCapacity (copyUnion k F) ^ r := by
      have h1 := indep_power_le_capacity_pow (copyUnion k F) r
      rw [family_indep_relabel (strongPower_copyUnion_iso k r F), indepNumber_copyUnion,
        Nat.cast_mul, Nat.cast_pow] at h1
      exact h1
    have hdiv : (indepNumber (strongPower F r) : ℝ) ≤
        (shannonCapacity (copyUnion k F) / k) ^ r := by
      rw [div_pow, le_div_iff₀ (pow_pos hkpos r)]
      linarith
    calc (indepNumber (strongPower F r) : ℝ) ^ (1 / (r : ℝ))
        ≤ ((shannonCapacity (copyUnion k F) / k) ^ r) ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ = shannonCapacity (copyUnion k F) / k := by
          rw [one_div]; exact Real.pow_rpow_inv_natCast (div_nonneg hc0 hkpos.le) hr.ne'

private def strongPower_congr_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (e : G₁ ≃g G₂) (n : ℕ) : strongPower G₁ n ≃g strongPower G₂ n := by
  refine ⟨Equiv.arrowCongr (Equiv.refl (Fin n)) e.toEquiv, fun {x y} => ?_⟩
  constructor
  · intro h
    refine ⟨fun he => h.1 (funext fun i => congrArg e (congrFun he i)), fun i => ?_⟩
    exact (h.2 i).imp (fun he => e.injective he) (fun ha => e.map_rel_iff.mp ha)
  · intro h
    refine ⟨fun he => h.1 (funext fun i => e.injective (congrFun he i)), fun i => ?_⟩
    exact (h.2 i).imp (fun he => congrArg e he) (fun ha => e.map_rel_iff.mpr ha)

private def BinVert (V W : Type) : Bool → Type
  | false => V
  | true => W

private instance instFintypeBinVert (b : Bool) : Fintype (BinVert V W b) := by
  cases b
  · exact ‹Fintype V›
  · exact ‹Fintype W›

private def BinGraph (G : SimpleGraph V) (H : SimpleGraph W) : ∀ b : Bool, SimpleGraph (BinVert V W b)
  | false => G
  | true => H

private def disjointUnion_eq_familyUnion_iso (G : SimpleGraph V) (H : SimpleGraph W) :
    disjointUnionGraph G H ≃g familyUnion (BinGraph G H) := by
  let e : V ⊕ W ≃ Σ b : Bool, BinVert V W b :=
    ⟨fun x => match x with | Sum.inl v => ⟨false, v⟩ | Sum.inr w => ⟨true, w⟩,
      fun y => match y with | ⟨false, v⟩ => Sum.inl v | ⟨true, w⟩ => Sum.inr w,
      fun x => by cases x <;> rfl,
      fun y => by rcases y with ⟨b, y⟩; cases b <;> rfl⟩
  refine ⟨e, fun {x y} => ?_⟩
  cases x <;> cases y <;> simp [e, familyUnion, BinGraph, disjointUnionGraph]

/-- Equation (11) / `eq:union-sum`: independence number of the `N`-th strong power of a binary
disjoint union as a binomial sum over mixed powers. -/
theorem indepNumber_strongPower_binary_union (G : SimpleGraph V) (H : SimpleGraph W) (N : ℕ) :
    indepNumber (strongPower (disjointUnionGraph G H) N) =
      ∑ j ∈ Finset.range (N + 1),
        N.choose j * indepNumber (strongProd (strongPower G (N - j)) (strongPower H j)) := by
  classical
  let Fam := BinGraph G H
  have h1 : indepNumber (strongPower (disjointUnionGraph G H) N) =
      ∑ t : Fin N → Bool, indepNumber (familyProduct (fun r => Fam (t r))) := by
    have he := strongPower_congr_iso (disjointUnion_eq_familyUnion_iso G H) N
    rw [family_indep_relabel he]
    exact indep_union_power_eq_sum Fam N
  rw [h1]
  have htag (t : Fin N → Bool) :
      indepNumber (familyProduct (fun r => Fam (t r))) =
        indepNumber (strongProd (strongPower G (N - (Finset.univ.filter (fun r => t r = true)).card))
          (strongPower H (Finset.univ.filter (fun r => t r = true)).card)) := by
    have hcount_f : Fintype.card {r : Fin N // t r = false} =
        N - (Finset.univ.filter (fun r => t r = true)).card := by
      have hsum : (Finset.univ.filter (fun r : Fin N => t r = true)).card +
          (Finset.univ.filter (fun r : Fin N => ¬ t r = true)).card = N := by
        simpa [Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
            (p := fun r => t r = true)
      have hff : (Finset.univ.filter (fun r : Fin N => t r = false)) =
          (Finset.univ.filter (fun r : Fin N => ¬ t r = true)) := by
        ext r; simp [Bool.not_eq_true]
      rw [Fintype.card_subtype, hff]
      omega
    have hcount_t : Fintype.card {r : Fin N // t r = true} =
        (Finset.univ.filter (fun r => t r = true)).card := Fintype.card_subtype _
    have hiso1 := tagSlotsIso Fam t
    let iso2 : familyProduct (fun b : Bool => strongPower (Fam b) (Fintype.card {r : Fin N // t r = b})) ≃g
        strongProd (strongPower G (Fintype.card {r : Fin N // t r = false}))
          (strongPower H (Fintype.card {r : Fin N // t r = true})) := by
      let e : (∀ b : Bool, Fin (Fintype.card {r : Fin N // t r = b}) → BinVert V W b) ≃
          ((Fin (Fintype.card {r : Fin N // t r = false}) → V) ×
           (Fin (Fintype.card {r : Fin N // t r = true}) → W)) :=
        ⟨fun x => (x false, x true),
          fun y b => match b with | false => y.1 | true => y.2,
          fun x => by ext b; cases b <;> rfl,
          fun y => rfl⟩
      refine ⟨e, fun {x y} => ?_⟩
      constructor
      · intro h
        refine ⟨fun he => h.1 (by simp [he]), fun b => ?_⟩
        cases b
        · exact h.2.1
        · exact h.2.2
      · intro h
        refine ⟨fun he => h.1 (e.injective he), h.2 false, h.2 true⟩
    rw [← family_indep_relabel hiso1, family_indep_relabel iso2, hcount_f, hcount_t]
  simp_rw [htag]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin N → Bool)))
    (t := Finset.range (N + 1))
    (g := fun t : Fin N → Bool => (Finset.univ.filter (fun r => t r = true)).card)
    (fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by simp))))
    (fun t => indepNumber (strongProd (strongPower G (N - (Finset.univ.filter (fun r => t r = true)).card))
      (strongPower H (Finset.univ.filter (fun r => t r = true)).card)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ t ∈ Finset.univ.filter (fun t : Fin N → Bool =>
      (Finset.univ.filter (fun r => t r = true)).card = j),
      indepNumber (strongProd (strongPower G (N - (Finset.univ.filter (fun r => t r = true)).card))
        (strongPower H (Finset.univ.filter (fun r => t r = true)).card)) =
      (Finset.univ.filter (fun t : Fin N → Bool =>
        (Finset.univ.filter (fun r => t r = true)).card = j)).card *
      indepNumber (strongProd (strongPower G (N - j)) (strongPower H j)) := by
    calc _ = ∑ _t ∈ Finset.univ.filter (fun t : Fin N → Bool =>
            (Finset.univ.filter (fun r => t r = true)).card = j),
            indepNumber (strongProd (strongPower G (N - j)) (strongPower H j)) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  congr 1
  have hchoose : (Finset.univ.filter (fun t : Fin N → Bool =>
      (Finset.univ.filter (fun r => t r = true)).card = j)).card =
      ((Finset.univ : Finset (Fin N)).powersetCard j).card := by
    refine Finset.card_bij (fun t _ => Finset.univ.filter (fun r => t r = true)) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro t₁ _ t₂ _ h
      funext r
      have hr : r ∈ Finset.univ.filter (fun r => t₁ r = true) ↔
          r ∈ Finset.univ.filter (fun r => t₂ r = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      cases h₁ : t₁ r <;> cases h₂ : t₂ r <;> simp_all
    · intro S hS
      obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨fun r => decide (r ∈ S), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        convert hSc
        ext r; simp
      · ext r; simp
  rw [hchoose, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Generic binomial expansion for `((k · F^{⊠ p}) ⊔ (l · F'))^{⊠ N}` over arbitrary finite
graphs `F, F'` (keeps `Fintype` synthesis depth small). -/
theorem indepNumber_strongPower_union_copyPower (F : SimpleGraph V) (F' : SimpleGraph W)
    (k l p N : ℕ) :
    indepNumber (strongPower (disjointUnionGraph (copyUnion k (strongPower F p)) (copyUnion l F')) N) =
      ∑ j ∈ Finset.range (N + 1),
        N.choose j * (k ^ (N - j) * l ^ j *
          indepNumber (strongProd (strongPower F (p * (N - j))) (strongPower F' j))) := by
  rw [indepNumber_strongPower_binary_union]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hiso : strongProd (strongPower (copyUnion k (strongPower F p)) (N - j))
      (strongPower (copyUnion l F') j) ≃g
      copyUnion (k ^ (N - j) * l ^ j)
        (strongProd (strongPower F (p * (N - j))) (strongPower F' j)) := by
    let i1 := (strongPower_copyUnion_iso k (N - j) (strongPower F p)).trans
      (copyUnion_congr (k ^ (N - j)) (strongPower_mul_iso F p (N - j)))
    let i2 := strongPower_copyUnion_iso l j F'
    exact (strongProd_congr i1 i2).trans (copyUnion_strongProd_copyUnion_iso _ _ _ _)
  rw [family_indep_relabel hiso, indepNumber_copyUnion]

end CopyUnion

section BinomialChebyshev

private lemma choose_succ_mul_succ (n j : ℕ) :
    (n + 1).choose (j + 1) * (j + 1) = (n + 1) * n.choose j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ (n + 1) (j + 1), add_mul]
      have h1 := ih (j + 1)
      have h2 := ih j
      have hmul : (n + 1).choose (j + 1) * (j + 1 + 1) =
          (n + 1).choose (j + 1) * (j + 1) + (n + 1).choose (j + 1) := by ring
      rw [hmul, h2, h1, Nat.choose_succ_succ n j]
      ring

/-- Sum of binomial weights `∑_{j=0}^N C(N,j) (1-π)^{N-j} π^j = 1`. -/
private lemma binomial_weights_sum (N : ℕ) (π : ℝ) :
    ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j = 1 := by
  have h := add_pow π (1 - π) N
  rw [add_sub_cancel, one_pow] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- First moment of binomial weights: `∑_{j=0}^N j * w_j = N * π`. -/
private lemma binomial_weights_mean (N : ℕ) (π : ℝ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) * ((N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j) =
      (N : ℝ) * π := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((j + 1 : ℕ) : ℝ) * (((n + 1).choose (j + 1) : ℝ) * (1 - π) ^ (n + 1 - (j + 1)) * π ^ (j + 1)) =
        ((n + 1 : ℕ) : ℝ) * π * ((n.choose j : ℝ) * (1 - π) ^ (n - j) * π ^ j) := by
      intro j _
      have hch : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        exact_mod_cast choose_succ_mul_succ n j
      rw [Nat.succ_sub_succ, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * (((n + 1).choose (j + 1) : ℝ) * (1 - π) ^ (n - j) * (π ^ j * π))
          = (((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (1 - π) ^ (n - j) * π ^ j * π := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) * (1 - π) ^ (n - j) * π ^ j * π := by rw [hch]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_weights_sum n π, mul_one]

/-- Second factorial moment of binomial weights:
`∑_{j=0}^N j(j-1) w_j = N(N-1) π^2`. -/
private lemma binomial_weights_second_fact (N : ℕ) (π : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
      (j : ℝ) * ((j : ℝ) - 1) * ((N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j) =
      (N : ℝ) * ((N : ℝ) - 1) * π ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [Finset.sum_range_succ]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, sub_self, mul_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
            (((m + 2).choose (j + 2) : ℝ) * (1 - π) ^ (m + 2 - (j + 2)) * π ^ (j + 2)) =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * π ^ 2 *
            ((m.choose j : ℝ) * (1 - π) ^ (m - j) * π ^ j) := by
        intro j _
        have h1 := choose_succ_mul_succ (m + 1) (j + 1)
        have h2 := choose_succ_mul_succ m j
        have hch : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((m + 2).choose (j + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          have hnat : (j + 2) * ((j + 1) * (m + 2).choose (j + 2)) =
              (m + 2) * ((m + 1) * m.choose j) := by
            calc (j + 2) * ((j + 1) * (m + 2).choose (j + 2))
                = (j + 1) * ((m + 2).choose (j + 2) * (j + 2)) := by ring
              _ = (j + 1) * ((m + 2) * (m + 1).choose (j + 1)) := by rw [h1]
              _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
              _ = (m + 2) * ((m + 1) * m.choose j) := by rw [h2]
          have hreal : (((j + 2) * ((j + 1) * (m + 2).choose (j + 2)) : ℕ) : ℝ) =
              (((m + 2) * ((m + 1) * m.choose j) : ℕ) : ℝ) := congrArg Nat.cast hnat
          push_cast at hreal ⊢
          linarith
        have hsub : m + 2 - (j + 2) = m - j := by omega
        rw [hsub, pow_add]
        have hj1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hj1, hm1]
        calc ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
              (((m + 2).choose (j + 2) : ℝ) * (1 - π) ^ (m - j) * (π ^ j * π ^ 2))
            = (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((m + 2).choose (j + 2) : ℝ)) *
              (1 - π) ^ (m - j) * π ^ j * π ^ 2 := by ring
          _ = (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ)) *
              (1 - π) ^ (m - j) * π ^ j * π ^ 2 := by rw [hch]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_weights_sum m π, mul_one]

/-- Finite-sum Chebyshev inequality for the binomial distribution:
at least half of the binomial weight lies within `√(2N)` of the mean `Nπ`. -/
private lemma binomial_chebyshev_half {N : ℕ} (hN : 1 ≤ N) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (1 / 2 : ℝ) ≤
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => |(j : ℝ) - (N : ℝ) * π| ≤ Real.sqrt (2 * N)),
        (N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j := by
  let w (j : ℕ) : ℝ := (N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hvar : ∑ j ∈ Finset.range (N + 1), ((j : ℝ) - (N : ℝ) * π) ^ 2 * w j =
      (N : ℝ) * π * (1 - π) := by
    have hexp (j : ℕ) : ((j : ℝ) - (N : ℝ) * π) ^ 2 * w j =
        (j : ℝ) * ((j : ℝ) - 1) * w j + (1 - 2 * (N : ℝ) * π) * ((j : ℝ) * w j) +
        ((N : ℝ) * π) ^ 2 * w j := by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [binomial_weights_second_fact N π, binomial_weights_mean N π, binomial_weights_sum N π]
    ring
  let S := (Finset.range (N + 1)).filter (fun j : ℕ => |(j : ℝ) - (N : ℝ) * π| ≤ Real.sqrt (2 * N))
  let Sc := (Finset.range (N + 1)).filter (fun j : ℕ => ¬ |(j : ℝ) - (N : ℝ) * π| ≤ Real.sqrt (2 * N))
  have hsplit : ∑ j ∈ S, w j + ∑ j ∈ Sc, w j = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, binomial_weights_sum N π]
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have htail : (2 * (N : ℝ)) * ∑ j ∈ Sc, w j ≤ (N : ℝ) * π * (1 - π) := by
    rw [Finset.mul_sum, ← hvar]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
        mul_nonneg (sq_nonneg _) (hw j))
    have hgt : Real.sqrt (2 * N) < |(j : ℝ) - (N : ℝ) * π| :=
      lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hsq : 2 * (N : ℝ) ≤ ((j : ℝ) - (N : ℝ) * π) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
      rwa [Real.sq_sqrt hNpos.le, sq_abs] at h1
    exact mul_le_mul_of_nonneg_right hsq (hw j)
  have hpi : π * (1 - π) ≤ 1 := by nlinarith
  have htail2 : ∑ j ∈ Sc, w j ≤ 1 / 2 := by
    have hle : (2 * (N : ℝ)) * ∑ j ∈ Sc, w j ≤ (N : ℝ) := by
      calc (2 * (N : ℝ)) * ∑ j ∈ Sc, w j
          ≤ (N : ℝ) * (π * (1 - π)) := by linarith
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hpi (by positivity)
        _ = (N : ℝ) := mul_one _
    have hN1 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    nlinarith
  change (1 / 2 : ℝ) ≤ ∑ j ∈ S, w j
  linarith

end BinomialChebyshev

/-- Objective function in equation (10): `f(τ) = k · a^p · (c / τ)^p + l · τ`. -/
noncomputable def unionObjective (m k l p : ℕ) (τ : ℝ) : ℝ :=
  (k : ℝ) * (sympA m : ℝ) ^ p * ((sympC m : ℝ) / τ) ^ p + (l : ℝ) * τ

lemma unionObjective_eq_n (m k l p : ℕ) (τ : ℝ) :
    unionObjective m k l p τ = (k : ℝ) * ((sympN m : ℝ) / τ) ^ p + (l : ℝ) * τ := by
  have hn : (sympN m : ℝ) = (sympA m : ℝ) * (sympC m : ℝ) := by
    exact_mod_cast (sympA_mul_sympC m).symm
  dsimp [unionObjective]
  rw [hn, mul_div_assoc, mul_pow, mul_assoc]

lemma hasDerivAt_unionObjective {m k l p : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (unionObjective m k l p)
      (-((p : ℝ) * ((k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p) / τ ^ (p + 1)) + (l : ℝ)) τ := by
  have h1 : HasDerivAt (fun x : ℝ => (x ^ p)⁻¹) (-((p : ℝ) * τ ^ (p - 1)) / (τ ^ p) ^ 2) τ :=
    (hasDerivAt_pow p τ).fun_inv (pow_ne_zero p hτ)
  have h2 : HasDerivAt (fun x : ℝ => (k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p * (x ^ p)⁻¹)
      ((k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p * (-((p : ℝ) * τ ^ (p - 1)) / (τ ^ p) ^ 2)) τ :=
    h1.const_mul _
  have h3 : HasDerivAt (fun x : ℝ => (l : ℝ) * x) (l : ℝ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (l : ℝ)
  have h4 : HasDerivAt (fun x : ℝ =>
      (k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p * (x ^ p)⁻¹ + (l : ℝ) * x)
      ((k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p * (-((p : ℝ) * τ ^ (p - 1)) / (τ ^ p) ^ 2) + (l : ℝ)) τ :=
    h2.add h3
  have heq : (fun x : ℝ => (k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p * (x ^ p)⁻¹ + (l : ℝ) * x) =
      unionObjective m k l p := by
    ext x
    simp only [unionObjective, div_eq_mul_inv, mul_pow, inv_pow, mul_assoc]
  rw [heq] at h4
  refine h4.congr_deriv ?_
  cases p with
  | zero => simp
  | succ q =>
    simp only [Nat.add_sub_cancel]
    have hpow : (τ ^ (q + 1)) ^ 2 = τ ^ q * τ ^ (q + 1 + 1) := by
      rw [sq, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hτ, pow_ne_zero q hτ, pow_ne_zero (q + 2) hτ]

lemma unionObjective_deriv_mul {m k l p : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    τ * (-((p : ℝ) * ((k : ℝ) * (sympA m : ℝ) ^ p * (sympC m : ℝ) ^ p) / τ ^ (p + 1)) + (l : ℝ)) =
      (l : ℝ) * τ - (p : ℝ) * ((k : ℝ) * (sympA m : ℝ) ^ p * ((sympC m : ℝ) / τ) ^ p) := by
  rw [div_pow, pow_succ]
  field_simp [hτ, pow_ne_zero p hτ]
  ring

private lemma deriv_nonpos_of_isMinOn_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmin : IsMinOn f (Set.Icc a b) b) (hd : HasDerivAt f d b) : d ≤ 0 := by
  have htend : Tendsto (slope f b) (𝓝[<] b) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE b)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨ht.1.le, ht.2.le⟩))
    (sub_neg.mpr ht.2).le

private lemma deriv_nonneg_of_isMinOn_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmin : IsMinOn f (Set.Icc a b) a) (hd : HasDerivAt f d a) : 0 ≤ d := by
  have htend : Tendsto (slope f a) (𝓝[>] a) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE a)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨ht.1.le, ht.2.le⟩)) (sub_pos.mpr ht.1).le

/-- Individual and product capacities for `G = k · Σ_mᶜ^{⊠ p}` and `H = l · Σ_m`:
`Θ(G) = s`, `Θ(H) = l b`, `Θ(G ⊠ H) = s l c` where `s = k a^p`. -/
theorem symplectic_union_individual_capacities {m k l p : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l) (hp : 1 ≤ p) :
    let G := copyUnion k (strongPower (symplecticGraph m)ᶜ p)
    let H := copyUnion l (symplecticGraph m)
    let s : ℝ := (k : ℝ) * (sympA m : ℝ) ^ p
    shannonCapacity G = s ∧
    shannonCapacity H = (l : ℝ) * (sympB m : ℝ) ∧
    shannonCapacity (strongProd G H) = s * (l : ℝ) * (sympC m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (SymplecticVert m) := symplecticVert_nonempty hm1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [shannonCapacity_copyUnion hk, capacity_strongPower, symplectic_compl_capacity_eq hm1]
  · rw [shannonCapacity_copyUnion hl, symplectic_capacity_eq hm1]
  · have hiso : strongProd (copyUnion k (strongPower (symplecticGraph m)ᶜ p))
        (copyUnion l (symplecticGraph m)) ≃g
        copyUnion (k * l) (strongProd (strongPower (symplecticGraph m)ᶜ p)
          (strongPower (symplecticGraph m) 1)) := by
      let iso1 : symplecticGraph m ≃g strongPower (symplecticGraph m) 1 :=
        ⟨(Equiv.funUnique (Fin 1) (SymplecticVert m)).symm, fun {x y} => by
          constructor
          · intro h
            exact (h.2 0).resolve_left (fun he => h.1 (funext fun i => by
              simpa only [Fin.fin_one_eq_zero i] using he))
          · intro h
            exact ⟨fun he => h.ne (congrFun he 0), fun i => Or.inr h⟩⟩
      exact (copyUnion_strongProd_copyUnion_iso k l _ _).trans
        (copyUnion_congr (k * l) (strongProd_congr SimpleGraph.Iso.refl iso1))
    rw [capacity_relabel hiso, shannonCapacity_copyUnion (Nat.mul_pos hk hl),
      (symplectic_mixed_product_exact hm p 1).2]
    have hmin : min ((sympA m : ℝ) ^ p * (sympC m : ℝ) ^ 1)
        (((sympN m : ℝ) / (sympB m : ℝ)) ^ p * (sympB m : ℝ) ^ 1) =
        (sympA m : ℝ) ^ p * (sympC m : ℝ) := by
      rw [pow_one, pow_one, min_eq_left_iff]
      have hn : (sympN m : ℝ) = (sympA m : ℝ) * (sympC m : ℝ) := by
        exact_mod_cast (sympA_mul_sympC m).symm
      have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
      have hbc : (sympB m : ℝ) ≤ (sympC m : ℝ) := Nat.cast_le.mpr (sympB_le_sympC hm)
      have h1 : (1 : ℝ) ≤ (sympC m : ℝ) / (sympB m : ℝ) := (one_le_div hbpos).2 hbc
      have hpow : (1 : ℝ) ≤ ((sympC m : ℝ) / (sympB m : ℝ)) ^ (p - 1) := one_le_pow₀ h1
      have hmul : ((sympN m : ℝ) / (sympB m : ℝ)) ^ p * (sympB m : ℝ) =
          (sympA m : ℝ) ^ p * (sympC m : ℝ) * ((sympC m : ℝ) / (sympB m : ℝ)) ^ (p - 1) := by
        rw [hn, mul_div_assoc, mul_pow, div_pow, div_pow]
        have hp1 : (sympC m : ℝ) ^ p = (sympC m : ℝ) * (sympC m : ℝ) ^ (p - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ, mul_comm]
        have hp2 : (sympB m : ℝ) ^ p = (sympB m : ℝ) * (sympB m : ℝ) ^ (p - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ, mul_comm]
        rw [hp1, hp2]
        field_simp [hbpos.ne', pow_ne_zero (p - 1) hbpos.ne']
      rw [hmul]
      exact le_mul_of_one_le_right (by positivity) hpow
    rw [hmin, Nat.cast_mul]
    ring

set_option maxHeartbeats 400000 in
private theorem union_capacity_exact_of_mixed {V W : Type} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (F : SimpleGraph V) (F' : SimpleGraph W)
    {m k l p : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l) (_hp : 1 ≤ p)
    (hmixed : ∀ i j : ℕ,
      (indepNumber (strongProd (strongPower F i) (strongPower F' j)) : ℝ) =
        min ((sympA m : ℝ) ^ i * (sympC m : ℝ) ^ j)
            (((sympN m : ℝ) / (sympB m : ℝ)) ^ i * (sympB m : ℝ) ^ j)) :
    let G := copyUnion k (strongPower F p)
    let H := copyUnion l F'
    shannonCapacity (disjointUnionGraph G H) =
      sInf (unionObjective m k l p '' Set.Icc (sympB m : ℝ) (sympC m : ℝ)) ∧
    ∃ τ₀ ∈ Set.Icc (sympB m : ℝ) (sympC m : ℝ),
      IsMinOn (unionObjective m k l p) (Set.Icc (sympB m : ℝ) (sympC m : ℝ)) τ₀ ∧
      shannonCapacity (disjointUnionGraph G H) = unionObjective m k l p τ₀ := by
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (Fin k × (Fin p → V)) :=
    ⟨(⟨0, hk⟩, fun _ => Classical.choice ‹Nonempty V›)⟩
  have : Nonempty (Fin l × W) :=
    ⟨(⟨0, hl⟩, Classical.choice ‹Nonempty W›)⟩
  let G := copyUnion k (strongPower F p)
  let H := copyUnion l F'
  let b : ℝ := sympB m
  let c : ℝ := sympC m
  let n : ℝ := sympN m
  let a : ℝ := sympA m
  let f := unionObjective m k l p
  have hbpos : 0 < b := by dsimp [b, sympB]; positivity
  have hcpos : 0 < c := by dsimp [c, sympC]; positivity
  have hapos : 0 < a := by
    dsimp [a, sympA]
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    exact_mod_cast (by omega : 0 < 2 ^ m - 1)
  have hnac : n = a * c := by dsimp [n, a, c]; exact_mod_cast (sympA_mul_sympC m).symm
  have hnpos : 0 < n := by rw [hnac]; positivity
  have hbc : b ≤ c := Nat.cast_le.mpr (sympB_le_sympC hm)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  -- Binomial expansion of α((G ⊔ H)^{⊠ N}) (eq. (11))
  have hsum_eq (N : ℕ) :
      (indepNumber (strongPower (disjointUnionGraph G H) N) : ℝ) =
        ∑ j ∈ Finset.range (N + 1),
          (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
          min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j) := by
    rw [indepNumber_strongPower_union_copyPower F F' k l p N, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      hmixed (p * (N - j)) j]
    ring
  -- Upper bound: ∀ τ ∈ [b, c], Θ(G ⊔ H) ≤ f τ
  have hupper (τ : ℝ) (hτ : τ ∈ Set.Icc b c) :
      shannonCapacity (disjointUnionGraph G H) ≤ f τ := by
    have hτpos : 0 < τ := hbpos.trans_le hτ.1
    have hfnonneg : 0 ≤ f τ := by dsimp [f, unionObjective]; positivity
    apply capacity_le_of_power_bound _ hfnonneg
    intro N _
    rw [hsum_eq N]
    calc ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
            min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j)
        ≤ ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
            ((n / τ) ^ (p * (N - j)) * τ ^ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (symplectic_mixed_min_le_of_mem hm (p * (N - j)) j hτ) (by positivity)
      _ = ∑ j ∈ Finset.range (N + 1),
            ((l : ℝ) * τ) ^ j * ((k : ℝ) * (n / τ) ^ p) ^ (N - j) * (N.choose j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_mul, mul_pow, mul_pow]
          ring
      _ = ((l : ℝ) * τ + (k : ℝ) * (n / τ) ^ p) ^ N := (add_pow _ _ N).symm
      _ = f τ ^ N := by dsimp only [f]; rw [add_comm, unionObjective_eq_n]
  -- Existence of minimizer τ₀ ∈ [b, c]
  have hcont : ContinuousOn f (Set.Icc b c) := by
    refine ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id)
    refine continuousOn_const.mul (ContinuousOn.pow ?_ p)
    exact continuousOn_const.div continuousOn_id fun x hx => (hbpos.trans_le hx.1).ne'
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨b, le_rfl, hbc⟩ hcont
  have hτ₀_pos : 0 < τ₀ := hbpos.trans_le hτ₀_mem.1
  have hfτ₀_pos : 0 < f τ₀ := by dsimp [f, unionObjective]; positivity
  -- Lower bound: f τ₀ ≤ Θ(G ⊔ H)
  have hlower : f τ₀ ≤ shannonCapacity (disjointUnionGraph G H) := by
    let π : ℝ := (l : ℝ) * τ₀ / f τ₀
    have hπ_pos : 0 < π := div_pos (mul_pos hlpos hτ₀_pos) hfτ₀_pos
    have h1mπ : 1 - π = (k : ℝ) * (n / τ₀) ^ p / f τ₀ := by
      dsimp [π]
      have hf_eq : f τ₀ = (k : ℝ) * (n / τ₀) ^ p + (l : ℝ) * τ₀ := unionObjective_eq_n m k l p τ₀
      field_simp [hfτ₀_pos.ne']
      linarith
    have hπ_lt1 : π < 1 := by
      have : 0 < 1 - π := by rw [h1mπ]; positivity
      linarith
    -- Derivative sign at τ₀
    let df₀ : ℝ := -((p : ℝ) * ((k : ℝ) * a ^ p * c ^ p) / τ₀ ^ (p + 1)) + (l : ℝ)
    have hderiv : HasDerivAt f df₀ τ₀ := hasDerivAt_unionObjective hτ₀_pos.ne'
    have hsign_eq : τ₀ * df₀ = f τ₀ * ((p + 1 : ℝ) * π - (p : ℝ)) := by
      have h1 := unionObjective_deriv_mul (m := m) (k := k) (l := l) (p := p) hτ₀_pos.ne'
      have h2 : τ₀ * df₀ = (l : ℝ) * τ₀ - (p : ℝ) * ((k : ℝ) * a ^ p * (c / τ₀) ^ p) := h1
      rw [h2]
      dsimp [π]
      have hf_def : f τ₀ = (k : ℝ) * a ^ p * (c / τ₀) ^ p + (l : ℝ) * τ₀ := rfl
      field_simp [hfτ₀_pos.ne']
      rw [hf_def]
      ring
    -- Uniform lower bound on the ratio for every j in the Chebyshev set S
    have hratio (N : ℕ) (j : ℕ) (hjN : j ≤ N)
        (hjS : |(j : ℝ) - (N : ℝ) * π| ≤ Real.sqrt (2 * N)) :
        ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))) *
          ((n / τ₀) ^ (p * (N - j)) * τ₀ ^ j) ≤
          min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j) := by
      have hbc_pos : 0 < b / c := div_pos hbpos hcpos
      have hbc_le1 : b / c ≤ 1 := (div_le_one hcpos).2 hbc
      have hbound_at (τ : ℝ) (hτ : τ ∈ Set.Icc b c) :
          ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))) *
            ((n / τ₀) ^ (p * (N - j)) * τ₀ ^ j) ≤
            (n / τ) ^ (p * (N - j)) * τ ^ j := by
        have hτpos : 0 < τ := hbpos.trans_le hτ.1
        let D : ℤ := (j : ℤ) - ((p * (N - j) : ℕ) : ℤ)
        have hD_real : (D : ℝ) =
            (p + 1 : ℝ) * ((j : ℝ) - (N : ℝ) * π) + (N : ℝ) * ((p + 1 : ℝ) * π - (p : ℝ)) := by
          dsimp [D]
          push_cast [Nat.cast_sub hjN]
          ring
        have hrat_eq : (n / τ) ^ (p * (N - j)) * τ ^ j =
            (τ / τ₀) ^ D * ((n / τ₀) ^ (p * (N - j)) * τ₀ ^ j) := by
          have h1 : (τ / τ₀) ^ D = (τ / τ₀) ^ (j : ℤ) / (τ / τ₀) ^ ((p * (N - j) : ℕ) : ℤ) :=
            zpow_sub₀ (div_pos hτpos hτ₀_pos).ne' _ _
          rw [h1, zpow_natCast, zpow_natCast, div_pow, div_pow, div_pow, div_pow]
          field_simp [hτpos.ne', hτ₀_pos.ne', pow_ne_zero (p * (N - j)) hτpos.ne',
            pow_ne_zero (p * (N - j)) hτ₀_pos.ne', pow_ne_zero j hτ₀_pos.ne']
        rw [hrat_eq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have htriv : (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N)) ≤ 1 :=
          Real.rpow_le_one hbc_pos.le hbc_le1 (by positivity)
        have hzpow_rpow (x : ℝ) (z : ℤ) : x ^ z = x ^ (z : ℝ) :=
          (Real.rpow_intCast x z).symm
        rw [hzpow_rpow _ D]
        by_cases hbeq : b = c
        · have hτeq : τ = τ₀ := by linarith [hτ.1, hτ.2, hτ₀_mem.1, hτ₀_mem.2]
          rw [hτeq, div_self hτ₀_pos.ne', Real.one_rpow]
          exact htriv
        · have hbltc : b < c := lt_of_le_of_ne hbc hbeq
          have hlo : b / c ≤ τ / τ₀ :=
            div_le_div₀ hτpos.le hτ.1 hτ₀_pos hτ₀_mem.2
          have hlo_inv : b / c ≤ τ₀ / τ :=
            div_le_div₀ hτ₀_pos.le hτ₀_mem.1 hτpos hτ.2
          by_cases hτc : τ₀ = c
          · have hdf_le : df₀ ≤ 0 := deriv_nonpos_of_isMinOn_right hbltc (hτc ▸ hτ₀_min) (hτc ▸ hderiv)
            have hsign : (p + 1 : ℝ) * π - (p : ℝ) ≤ 0 := by
              have : τ₀ * df₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ₀_pos.le hdf_le
              rw [hsign_eq] at this
              nlinarith
            have hD_le : (D : ℝ) ≤ (p + 1 : ℝ) * Real.sqrt (2 * N) := by
              have h1 : (j : ℝ) - (N : ℝ) * π ≤ Real.sqrt (2 * N) := (le_abs_self _).trans hjS
              nlinarith
            have hratio_le1 : τ / τ₀ ≤ 1 := (div_le_one hτ₀_pos).2 (hτc ▸ hτ.2)
            by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
            · calc (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))
                  ≤ (b / c) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_ge hbc_pos hbc_le1 hD_le
                _ ≤ (τ / τ₀) ^ (D : ℝ) := Real.rpow_le_rpow hbc_pos.le hlo hD0
            · push Not at hD0
              exact htriv.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
                (div_pos hτpos hτ₀_pos) hratio_le1 hD0.le)
          · by_cases hτb : τ₀ = b
            · have hdf_ge : 0 ≤ df₀ := deriv_nonneg_of_isMinOn_left hbltc (hτb ▸ hτ₀_min) (hτb ▸ hderiv)
              have hsign : 0 ≤ (p + 1 : ℝ) * π - (p : ℝ) := by
                have : 0 ≤ τ₀ * df₀ := mul_nonneg hτ₀_pos.le hdf_ge
                rw [hsign_eq] at this
                nlinarith
              have hD_ge : -((p + 1 : ℝ) * Real.sqrt (2 * N)) ≤ (D : ℝ) := by
                have h1 : -Real.sqrt (2 * N) ≤ (j : ℝ) - (N : ℝ) * π := (abs_le.mp hjS).1
                nlinarith
              have hratio_ge1 : 1 ≤ τ / τ₀ := (one_le_div hτ₀_pos).2 (hτb ▸ hτ.1)
              by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
              · exact htriv.trans (Real.one_le_rpow hratio_ge1 hD0)
              · push Not at hD0
                have hrew : (τ / τ₀) ^ (D : ℝ) = (τ₀ / τ) ^ (-(D : ℝ)) := by
                  rw [Real.rpow_neg (div_pos hτ₀_pos hτpos).le, ← Real.inv_rpow (div_pos hτ₀_pos hτpos).le,
                    inv_div]
                rw [hrew]
                calc (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))
                    ≤ (b / c) ^ (-(D : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_ge hbc_pos hbc_le1 (by linarith)
                  _ ≤ (τ₀ / τ) ^ (-(D : ℝ)) := Real.rpow_le_rpow hbc_pos.le hlo_inv (by linarith)
            · have hlt1 : b < τ₀ := lt_of_le_of_ne hτ₀_mem.1 (Ne.symm hτb)
              have hlt2 : τ₀ < c := lt_of_le_of_ne hτ₀_mem.2 hτc
              have hloc : IsLocalMin f τ₀ :=
                hτ₀_min.isLocalMin (Icc_mem_nhds hlt1 hlt2)
              have hdf0 : df₀ = 0 := hloc.hasDerivAt_eq_zero hderiv
              have hsign0 : (p + 1 : ℝ) * π - (p : ℝ) = 0 := by
                have : f τ₀ * ((p + 1 : ℝ) * π - (p : ℝ)) = 0 := by
                  rw [← hsign_eq, hdf0, mul_zero]
                exact (mul_eq_zero.mp this).resolve_left hfτ₀_pos.ne'
              have hD_abs : |(D : ℝ)| ≤ (p + 1 : ℝ) * Real.sqrt (2 * N) := by
                rw [hD_real, hsign0, mul_zero, add_zero, abs_mul, abs_of_pos (by positivity)]
                exact mul_le_mul_of_nonneg_left hjS (by positivity)
              by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
              · calc (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))
                    ≤ (b / c) ^ (D : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_ge hbc_pos hbc_le1 ((le_abs_self _).trans hD_abs)
                  _ ≤ (τ / τ₀) ^ (D : ℝ) := Real.rpow_le_rpow hbc_pos.le hlo hD0
              · push Not at hD0
                have hneg : -(D : ℝ) ≤ (p + 1 : ℝ) * Real.sqrt (2 * N) :=
                  (neg_le_abs _).trans hD_abs
                have hrew : (τ / τ₀) ^ (D : ℝ) = (τ₀ / τ) ^ (-(D : ℝ)) := by
                  rw [Real.rpow_neg (div_pos hτ₀_pos hτpos).le, ← Real.inv_rpow (div_pos hτ₀_pos hτpos).le,
                    inv_div]
                rw [hrew]
                calc (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))
                    ≤ (b / c) ^ (-(D : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_ge hbc_pos hbc_le1 hneg
                  _ ≤ (τ₀ / τ) ^ (-(D : ℝ)) := Real.rpow_le_rpow hbc_pos.le hlo_inv (by linarith)
      refine le_min ?_ (hbound_at b ⟨le_rfl, hbc⟩)
      have hval_c : (n / c) ^ (p * (N - j)) * c ^ j = a ^ (p * (N - j)) * c ^ j := by
        rw [hnac, mul_div_cancel_right₀ _ hcpos.ne']
      rw [← hval_c]
      exact hbound_at c ⟨hbc, le_rfl⟩
    -- Now combine with Chebyshev on the finite sum for every N ≥ 1
    have hpow_lower (N : ℕ) (hN : 1 ≤ N) :
        f τ₀ * ((1 / 2 : ℝ) ^ (1 / (N : ℝ)) *
          ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N) / (N : ℝ)))) ≤
          shannonCapacity (disjointUnionGraph G H) := by
      have hbc_pos : 0 < b / c := div_pos hbpos hcpos
      let S := (Finset.range (N + 1)).filter (fun j : ℕ => |(j : ℝ) - (N : ℝ) * π| ≤ Real.sqrt (2 * N))
      have hsum_lb :
          (1 / 2 : ℝ) * ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))) * f τ₀ ^ N ≤
            (indepNumber (strongPower (disjointUnionGraph G H) N) : ℝ) := by
        rw [hsum_eq N]
        have hsub : ∑ j ∈ S,
            (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
            min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j) ≤
            ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
            min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
        refine le_trans ?_ hsub
        have hcheb := binomial_chebyshev_half hN hπ_pos.le hπ_lt1.le
        calc (1 / 2 : ℝ) * ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))) * f τ₀ ^ N
            ≤ (∑ j ∈ S, (N.choose j : ℝ) * (1 - π) ^ (N - j) * π ^ j) *
              ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N)) * f τ₀ ^ N) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hcheb (by positivity)
          _ = ∑ j ∈ S,
              (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
              (((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N))) *
                ((n / τ₀) ^ (p * (N - j)) * τ₀ ^ j)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
              have hfpow : f τ₀ ^ N = f τ₀ ^ (N - j) * f τ₀ ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hjN]
              rw [h1mπ, hfpow, div_pow, mul_pow, ← pow_mul]
              dsimp [π]
              rw [div_pow ((l : ℝ) * τ₀) (f τ₀), mul_pow (l : ℝ) τ₀]
              field_simp [hfτ₀_pos.ne', pow_ne_zero (N - j) hfτ₀_pos.ne', pow_ne_zero j hfτ₀_pos.ne']
          _ ≤ ∑ j ∈ S,
              (N.choose j : ℝ) * (k : ℝ) ^ (N - j) * (l : ℝ) ^ j *
              min (a ^ (p * (N - j)) * c ^ j) ((n / b) ^ (p * (N - j)) * b ^ j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
              have hjS := (Finset.mem_filter.mp hj).2
              exact mul_le_mul_of_nonneg_left (hratio N j hjN hjS) (by positivity)
      have hroot := Real.rpow_le_rpow (by positivity) hsum_lb (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      refine le_trans ?_ (hroot.trans (indepNumber_strongPower_rpow_le_shannonCapacity _ hN))
      have hfr : (f τ₀ ^ N) ^ (1 / (N : ℝ)) = f τ₀ := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast hfτ₀_pos.le (by omega : N ≠ 0)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hbc_pos.le, hfr, mul_one_div]
      exact le_of_eq (by ring)
    -- Take N → ∞
    have htend1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp h0
    have htend2 : Tendsto (fun N : ℕ => (b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N) / (N : ℝ)))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => (p + 1 : ℝ) * Real.sqrt (2 * N) / (N : ℝ)) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun N : ℕ => Real.sqrt 2 * (1 / Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
          have hs : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs))
        have hmul : Tendsto (fun N : ℕ => (p + 1 : ℝ) * (Real.sqrt 2 * (1 / Real.sqrt (N : ℝ))))
            atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hsqrt
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        field_simp [hNpos.ne', hsNpos.ne']
        nlinarith [hsq]
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow (div_pos hbpos hcpos).ne').tendsto.comp h0
    have htend : Tendsto (fun N : ℕ => f τ₀ * ((1 / 2 : ℝ) ^ (1 / (N : ℝ)) *
        ((b / c) ^ ((p + 1 : ℝ) * Real.sqrt (2 * N) / (N : ℝ))))) atTop (𝓝 (f τ₀)) := by
      simpa using tendsto_const_nhds.mul (htend1.mul htend2)
    exact le_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact hpow_lower N hN)
  -- Conclude equality with f τ₀ and with sInf (f '' [b, c])
  have heq : shannonCapacity (disjointUnionGraph G H) = f τ₀ :=
    le_antisymm (hupper τ₀ hτ₀_mem) hlower
  have hsInf : sInf (f '' Set.Icc b c) = f τ₀ := by
    refine le_antisymm (csInf_le ⟨f τ₀, ?_⟩ ⟨τ₀, hτ₀_mem, rfl⟩) (le_csInf ⟨f τ₀, τ₀, hτ₀_mem, rfl⟩ ?_)
    · rintro _ ⟨τ, hτ, rfl⟩; exact hτ₀_min hτ
    · rintro _ ⟨τ, hτ, rfl⟩; exact hτ₀_min hτ
  exact ⟨heq.trans hsInf.symm, ⟨τ₀, hτ₀_mem, hτ₀_min, heq⟩⟩

/-- Exact Union Capacity (equation (10) of Section IV):
for `m ≥ 2` and `k, l, p ≥ 1`, putting `G = k · Σ_mᶜ^{⊠ p}` and `H = l · Σ_m`,
`Θ(G ⊔ H) = sInf ((unionObjective m k l p) '' [b, c])`, and the minimum is attained at some
`τ₀ ∈ [b, c]`. -/
theorem symplectic_union_capacity_exact {m k l p : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l) (hp : 1 ≤ p) :
    let G := copyUnion k (strongPower (symplecticGraph m)ᶜ p)
    let H := copyUnion l (symplecticGraph m)
    shannonCapacity (disjointUnionGraph G H) =
      sInf (unionObjective m k l p '' Set.Icc (sympB m : ℝ) (sympC m : ℝ)) ∧
    ∃ τ₀ ∈ Set.Icc (sympB m : ℝ) (sympC m : ℝ),
      IsMinOn (unionObjective m k l p) (Set.Icc (sympB m : ℝ) (sympC m : ℝ)) τ₀ ∧
      shannonCapacity (disjointUnionGraph G H) = unionObjective m k l p τ₀ := by
  have : Nonempty (SymplecticVert m) := symplecticVert_nonempty (by omega)
  exact union_capacity_exact_of_mixed (symplecticGraph m)ᶜ (symplecticGraph m) hm hk hl hp
    (fun i j => (symplectic_mixed_product_exact hm i j).1)

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
