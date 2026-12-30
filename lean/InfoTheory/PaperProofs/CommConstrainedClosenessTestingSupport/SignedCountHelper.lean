import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Fin
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Model
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.PoissonEnv
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.ActivePoint

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-! ### Balanced partitions and pair-collision bound -/

/-- Canonical balanced bucket assignment `x ↦ x % b`. -/
def canonBucket (k b : ℕ) (hb : 1 ≤ b) (x : Fin k) : Fin b :=
  ⟨x.1 % b, Nat.mod_lt _ hb⟩

/-- Permuted balanced bucket assignment `x ↦ (π x) % b`. -/
def permBucket {k b : ℕ} (hb : 1 ≤ b) (π : Equiv.Perm (Fin k)) (x : Fin k) : Fin b :=
  canonBucket k b hb (π x)

/-- Ceiling division `⌈k / b⌉ = (k + b - 1) / b`. -/
def ceilDiv (k b : ℕ) : ℕ := (k + b - 1) / b

lemma card_canonBucket_le (k b : ℕ) (hb : 1 ≤ b) (j : Fin b) :
    (Finset.univ.filter (fun x : Fin k => canonBucket k b hb x = j)).card ≤ ceilDiv k b := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hsub : Finset.univ.filter (fun x : Fin k => canonBucket k b hb x = j) ⊆
      (Finset.range (ceilDiv k b)).attach.image
        (fun q => if h : q.1 * b + j.1 < k then (⟨q.1 * b + j.1, h⟩ : Fin k) else ⟨0, hk_pos⟩) := by
    intro x hx
    have hmod : x.1 % b = j.1 := by
      have := (Finset.mem_filter.mp hx).2
      simpa [canonBucket, Fin.ext_iff] using this
    have hdiv : (x.1 / b) * b + x.1 % b = x.1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod x.1 b
    have hq_lt : x.1 / b < ceilDiv k b := by
      unfold ceilDiv
      have hxlt : x.1 < k := x.2
      have hle : (x.1 / b + 1) * b ≤ k + b - 1 := by
        have h1 : (x.1 / b + 1) * b = (x.1 / b) * b + b := by ring
        omega
      have h2 : x.1 / b + 1 ≤ (k + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr hle
      omega
    refine Finset.mem_image.mpr ⟨⟨x.1 / b, Finset.mem_range.mpr hq_lt⟩, Finset.mem_attach _ _, ?_⟩
    have hEq : (x.1 / b) * b + j.1 = x.1 := by omega
    have hlt : (x.1 / b) * b + j.1 < k := by omega
    rw [dite_eq_left hlt]
    exact Fin.ext hEq
  calc
    (Finset.univ.filter (fun x : Fin k => canonBucket k b hb x = j)).card
      ≤ ((Finset.range (ceilDiv k b)).attach.image _).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (ceilDiv k b)).attach.card := Finset.card_image_le
    _ = ceilDiv k b := by simp

lemma card_permBucket_le {k b : ℕ} (hb : 1 ≤ b) (π : Equiv.Perm (Fin k)) (j : Fin b) :
    (Finset.univ.filter (fun x : Fin k => permBucket hb π x = j)).card ≤ ceilDiv k b := by
  have hbij : (Finset.univ.filter (fun x : Fin k => permBucket hb π x = j)).card =
      (Finset.univ.filter (fun y : Fin k => canonBucket k b hb y = j)).card := by
    refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x1 _ x2 _ h; exact π.injective h
    · intro y hy
      refine ⟨π.symm y, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [permBucket] using (Finset.mem_filter.mp hy).2⟩
  rw [hbij]
  exact card_canonBucket_le k b hb j

lemma mul_ceilDiv_sub_one_le {k b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1) :
    b * (ceilDiv k b - 1) ≤ k - 1 := by
  unfold ceilDiv
  have h1 : 1 ≤ (k + b - 1) / b := by
    rw [Nat.le_div_iff_mul_le hb]; omega
  have h2 : b * ((k + b - 1) / b) ≤ k + b - 1 := Nat.mul_div_le (k + b - 1) b
  have h3 : b * ((k + b - 1) / b - 1) + b = b * ((k + b - 1) / b) := by
    cases hq : (k + b - 1) / b with
    | zero => omega
    | succ q => simp; ring
  omega

/-- Uniformly random permutation pair-collision bound:
    for `1 ≤ b ≤ k - 1` and distinct `i ≠ i'`, the fraction of permutations `π ∈ S_k`
    putting `i` and `i'` in the same bucket is at most `1 / b`. -/
lemma perm_pair_collision_le {k b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1)
    {i i' : Fin k} (hne : i ≠ i') :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => permBucket hb π i = permBucket hb π i')).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≤ 1 / (b : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  -- Count permutations by the ordered pair `(π i, π i')`
  -- For any fixed distinct `(u, v) : Fin k × Fin k`, the number of `π` with `π i = u ∧ π i' = v`
  -- is independent of `(u, v)`! (Specifically, `(k - 2)!`.)
  have hfiber_const : ∀ (u1 v1 u2 v2 : Fin k), u1 ≠ v1 → u2 ≠ v2 →
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π i = u1 ∧ π i' = v1)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π i = u2 ∧ π i' = v2)).card := by
    intro u1 v1 u2 v2 h1 h2
    -- Construct a permutation `τ` sending `u1 ↦ u2` and `v1 ↦ v2`
    let τ1 : Equiv.Perm (Fin k) := Equiv.swap u1 u2
    let τ2 : Equiv.Perm (Fin k) := Equiv.swap (τ1 v1) v2
    let τ : Equiv.Perm (Fin k) := τ2.trans τ1 -- Wait: `(τ2 ∘ τ1) u1 = τ2 u2`, need `τ1 v1 ≠ u2`
    -- Better: `τ = τ1.trans τ2` applies `τ1` first then `τ2`!
    -- `(τ1.trans τ2) u1 = τ2 (τ1 u1) = τ2 u2`: since `v1 ≠ u1`, `τ1 v1 ≠ τ1 u1 = u2`, and `v2 ≠ u2`, so `τ2 u2 = u2`!
    -- `(τ1.trans τ2) v1 = τ2 (τ1 v1) = v2`!
    have hτu : (τ1.trans τ2) u1 = u2 := by
      simp only [Equiv.trans_apply, τ1, τ2, Equiv.swap_apply_left]
      have hne1 : Equiv.swap u1 u2 v1 ≠ u2 := by
        intro heq; exact h1 (Equiv.swap u1 u2 |>.injective (by simpa [Equiv.swap_apply_left] using heq.symm))
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm h2
    have hτv : (τ1.trans τ2) v1 = v2 := by
      simp only [Equiv.trans_apply, τ2, Equiv.swap_apply_left]
    refine Finset.card_bij (fun π _ => π.trans (τ1.trans τ2)) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu, hv, hτu, hτv]⟩
    · intro π1 _ π2 _ heq
      ext x
      have h1' : (τ1.trans τ2) (π1 x) = (τ1.trans τ2) (π2 x) := by
        simpa [Equiv.trans_apply] using congrArg (fun σ : Equiv.Perm (Fin k) => σ x) heq
      exact congrArg Fin.val ((τ1.trans τ2).injective h1')
    · intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hu, hv⟩
      refine ⟨σ.trans (τ1.trans τ2).symm, ?_, by ext x; simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [hu]; exact (τ1.trans τ2).injective (by simp [hτu])
      · simp [hv]; exact (τ1.trans τ2).injective (by simp [hτv])
  let pairsAll : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let pairsCol : Finset (Fin k × Fin k) :=
    pairsAll.filter (fun p => canonBucket k b hb p.1 = canonBucket k b hb p.2)
  let fib0 := (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π i = ⟨0, by omega⟩ ∧ π i' = ⟨1, by omega⟩)).card
  have hcard_all : Fintype.card (Equiv.Perm (Fin k)) = pairsAll.card * fib0 := by
    rw [← Finset.card_univ]
    rw [Finset.card_eq_sum_card_fiberwise (t := pairsAll) (f := fun π : Equiv.Perm (Fin k) => (π i, π i'))
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (π.injective h)⟩)]
    have hcongr : ∀ p ∈ pairsAll,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => (π i, π i') = p)).card = fib0 := by
      intro ⟨u, v⟩ hp
      have huv : u ≠ v := (Finset.mem_filter.mp hp).2
      simpa [Prod.mk.injEq, fib0] using hfiber_const u v ⟨0, by omega⟩ ⟨1, by omega⟩ huv (by simp [Fin.ext_iff])
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hcard_col : (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => permBucket hb π i = permBucket hb π i')).card =
      pairsCol.card * fib0 := by
    rw [Finset.card_eq_sum_card_fiberwise (t := pairsCol) (f := fun π : Equiv.Perm (Fin k) => (π i, π i'))
      (fun π hπ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (π.injective h)⟩, ?_⟩
        exact (Finset.mem_filter.mp hπ).2)]
    have hcongr : ∀ p ∈ pairsCol,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => permBucket hb π i = permBucket hb π i')).filter
          (fun π => (π i, π i') = p)).card = fib0 := by
      intro ⟨u, v⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have huv : u ≠ v := (Finset.mem_filter.mp hp'.1).2
      have hcb : canonBucket k b hb u = canonBucket k b hb v := hp'.2
      have hfilt : (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => permBucket hb π i = permBucket hb π i')).filter
          (fun π => (π i, π i') = (u, v)) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π i = u ∧ π i' = v) := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by simp [permBucket, h1, h2, hcb], h1, h2⟩
      rw [hfilt]
      exact hfiber_const u v ⟨0, by omega⟩ ⟨1, by omega⟩ huv (by simp [Fin.ext_iff])
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hpairsAll_card : pairsAll.card = k * (k - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin k))) (f := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ u : Fin k, (pairsAll.filter (fun p => p.1 = u)).card = k - 1 := by
      intro u
      have hbij : (pairsAll.filter (fun p => p.1 = u)).card = (Finset.univ.erase u).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨a, c⟩ hp
          simp only [Finset.mem_filter, pairsAll, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hne', rfl⟩
          exact Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ _⟩
        · intro ⟨a1, c1⟩ h1 ⟨a2, c2⟩ h2 heq
          have ha1 : a1 = u := (Finset.mem_filter.mp h1).2
          have ha2 : a2 = u := (Finset.mem_filter.mp h2).2
          exact Prod.ext (ha1.trans ha2.symm) heq
        · intro c hc
          refine ⟨(u, c), ?_, rfl⟩
          simp only [Finset.mem_filter, pairsAll, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_erase.mp hc).1.symm, trivial⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun u _ => hfib u), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpairsCol_le : pairsCol.card ≤ k * (ceilDiv k b - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin k))) (f := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    calc
      ∑ u : Fin k, (pairsCol.filter (fun p => p.1 = u)).card
        ≤ ∑ _u : Fin k, (ceilDiv k b - 1) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hbij : (pairsCol.filter (fun p => p.1 = u)).card =
              ((Finset.univ.filter (fun v : Fin k => canonBucket k b hb v = canonBucket k b hb u)).erase u).card := by
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro ⟨a, c⟩ hp
              simp only [Finset.mem_filter, pairsCol, pairsAll, Finset.mem_univ, true_and] at hp
              rcases hp with ⟨⟨hne', hcb⟩, rfl⟩
              exact Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb.symm⟩⟩
            · intro ⟨a1, c1⟩ h1 ⟨a2, c2⟩ h2 heq
              have ha1 : a1 = u := (Finset.mem_filter.mp h1).2
              have ha2 : a2 = u := (Finset.mem_filter.mp h2).2
              exact Prod.ext (ha1.trans ha2.symm) heq
            · intro c hc
              have hc' := Finset.mem_erase.mp hc
              have hcb := (Finset.mem_filter.mp hc'.2).2
              refine ⟨(u, c), ?_, rfl⟩
              simp only [Finset.mem_filter, pairsCol, pairsAll, Finset.mem_univ, true_and]
              exact ⟨⟨hc'.1.symm, hcb.symm⟩, trivial⟩
          rw [hbij, Finset.card_erase_of_mem (s := Finset.univ.filter (fun v : Fin k => canonBucket k b hb v = canonBucket k b hb u)) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)]
          exact Nat.sub_le_sub_right (card_canonBucket_le k b hb (canonBucket k b hb u)) 1
      _ = k * (ceilDiv k b - 1) := by simp [smul_eq_mul]
  rw [hcard_col, hcard_all, hpairsAll_card]
  have hfib_pos : 0 < fib0 := by
    by_contra h0
    have : fib0 = 0 := by omega
    rw [this, mul_zero] at hcard_all
    have : 0 < Fintype.card (Equiv.Perm (Fin k)) := by
      rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos k
    omega
  have hfib_ne : (fib0 : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hfib_ne,
    div_le_div_iff₀ (by have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega); exact_mod_cast this) (by positivity)]
  have hnat : pairsCol.card * b ≤ k * (k - 1) := by
    calc pairsCol.card * b ≤ k * (ceilDiv k b - 1) * b := Nat.mul_le_mul_right b hpairsCol_le
      _ = k * (b * (ceilDiv k b - 1)) := by ring
      _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (mul_ceilDiv_sub_one_le hb hbk)
  have hcast : ((pairsCol.card : ℝ) * (b : ℝ)) ≤ ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### Rademacher fourth-moment and Paley–Zygmund bound -/

/-- Fourth moment of a Rademacher linear form `W(σ) = ∑_{i ∈ S} σ_i d_i`:
    `E_σ[W^2] = ∑_{i ∈ S} d_i^2` and `E_σ[W^4] ≤ 3 * (E_σ[W^2])^2`. -/
lemma rademacher_moments {k : ℕ} (S : Finset (Fin k)) (d : Fin k → ℝ) :
    ((2 : ℝ) ^ k)⁻¹ * (∑ σ : Fin k → Bool, (∑ i ∈ S, signVal (σ i) * d i) ^ 2) =
      ∑ i ∈ S, d i ^ 2 ∧
    ((2 : ℝ) ^ k)⁻¹ * (∑ σ : Fin k → Bool, (∑ i ∈ S, signVal (σ i) * d i) ^ 4) ≤
      3 * (∑ i ∈ S, d i ^ 2) ^ 2 := by
  classical
  -- Helper: expectation of a product of signs over `σ : Fin k → Bool`
  have hexp_prod : ∀ (A : Finset (Fin k)),
      ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, (∏ i ∈ A, signVal (σ i)) =
        if A = ∅ then 1 else 0 := by
    intro A
    by_cases hA : A = ∅
    · subst hA; simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    · rw [if_neg hA]
      rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨i0, hi0⟩
      -- Involution `σ ↦ update σ i0 (!σ i0)` negates the product!
      have hsum0 : ∑ σ : Fin k → Bool, (∏ i ∈ A, signVal (σ i)) = 0 := by
        have hinv : ∑ σ : Fin k → Bool, (∏ i ∈ A, signVal (σ i)) =
            ∑ σ : Fin k → Bool, (∏ i ∈ A, signVal ((Function.update σ i0 (!σ i0)) i)) := by
          let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
            { toFun := fun σ => Function.update σ i0 (!σ i0)
              invFun := fun σ => Function.update σ i0 (!σ i0)
              left_inv := fun σ => by
                funext j; by_cases hj : j = i0
                · subst hj; simp
                · simp [Function.update, hj]
              right_inv := fun σ => by
                funext j; by_cases hj : j = i0
                · subst hj; simp
                · simp [Function.update, hj] }
          exact (Equiv.sum_comp e (fun σ => ∏ i ∈ A, signVal (σ i))).symm
        have hneg : ∀ σ : Fin k → Bool,
            (∏ i ∈ A, signVal ((Function.update σ i0 (!σ i0)) i)) =
            -(∏ i ∈ A, signVal (σ i)) := by
          intro σ
          rw [← Finset.mul_prod_erase A (fun i => signVal ((Function.update σ i0 (!σ i0)) i)) hi0,
              ← Finset.mul_prod_erase A (fun i => signVal (σ i)) hi0]
          have hrest : ∏ i ∈ A.erase i0, signVal ((Function.update σ i0 (!σ i0)) i) =
              ∏ i ∈ A.erase i0, signVal (σ i) :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              simp [Function.update, hne]
          rw [hrest, Function.update_self, signVal_not]; ring
        simp_rw [hneg, Finset.sum_neg_distrib] at hinv
        linarith
      rw [hsum0, mul_zero]
  -- Pairwise sign expectation `E[σ_i σ_j] = δ_{ij}`
  have hexp2 : ∀ i j : Fin k,
      ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, signVal (σ i) * signVal (σ j) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq, signVal_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; field_simp
    · rw [if_neg hij]
      have hpair : ∀ σ : Fin k → Bool, signVal (σ i) * signVal (σ j) = ∏ x ∈ ({i, j} : Finset (Fin k)), signVal (σ x) :=
        fun σ => (Finset.prod_pair (f := fun x => signVal (σ x)) hij).symm
      simp_rw [hpair, hexp_prod]
      simp
  -- Quadruple sign expectation `E[σ_a σ_b σ_c σ_d]`
  have hexp4 : ∀ a b c d_idx : Fin k,
      ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool,
        signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ d_idx) =
      if (a = b ∧ c = d_idx) ∨ (a = c ∧ b = d_idx) ∨ (a = d_idx ∧ b = c) then 1 else 0 := by
    intro a b c e
    -- Compute the symmetric difference of `{a}, {b}, {c}, {e}`:
    by_cases h1 : a = b ∧ c = e
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_or, ↓reduceIte]
      have hsq : ∀ σ : Fin k → Bool, signVal (σ a) * signVal (σ a) * signVal (σ c) * signVal (σ c) = 1 := fun σ => by
        calc signVal (σ a) * signVal (σ a) * signVal (σ c) * signVal (σ c)
          = signVal (σ a) ^ 2 * signVal (σ c) ^ 2 := by ring
          _ = 1 := by rw [signVal_sq, signVal_sq, mul_one]
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      push_cast; exact inv_mul_cancel₀ h2k
    · by_cases h2 : a = c ∧ b = e
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [true_or, or_true, ↓reduceIte]
        have hsq : ∀ σ : Fin k → Bool, signVal (σ a) * signVal (σ b) * signVal (σ a) * signVal (σ b) = 1 := fun σ => by
          calc signVal (σ a) * signVal (σ b) * signVal (σ a) * signVal (σ b)
            = signVal (σ a) ^ 2 * signVal (σ b) ^ 2 := by ring
            _ = 1 := by rw [signVal_sq, signVal_sq, mul_one]
        simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
        simpa using inv_mul_cancel₀ h2k
      · by_cases h3 : a = e ∧ b = c
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [or_true, ↓reduceIte]
          have hsq : ∀ σ : Fin k → Bool, signVal (σ a) * signVal (σ b) * signVal (σ b) * signVal (σ a) = 1 := fun σ => by
            calc signVal (σ a) * signVal (σ b) * signVal (σ b) * signVal (σ a)
              = signVal (σ a) ^ 2 * signVal (σ b) ^ 2 := by ring
              _ = 1 := by rw [signVal_sq, signVal_sq, mul_one]
          simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
          simpa using inv_mul_cancel₀ h2k
        · -- Otherwise, some element among `a, b, c, e` appears an odd number of times (1 or 3),
          -- so flipping its sign negates the product!
          simp only [h1, h2, h3, or_self, ↓reduceIte]
          have hodd : ∃ x : Fin k,
              ((if a = x then 1 else 0) + (if b = x then 1 else 0) +
               (if c = x then 1 else 0) + (if e = x then 1 else 0)) % 2 = 1 := by
            by_cases hab : a = b
            · subst hab
              have hce : c ≠ e := fun h => h1 ⟨rfl, h⟩
              refine ⟨c, ?_⟩; by_cases hac : a = c <;> simp [hac, hce, Ne.symm hce]
            · by_cases hac : a = c
              · subst hac
                have hbe : b ≠ e := fun h => h2 ⟨rfl, h⟩
                refine ⟨b, ?_⟩; by_cases hae : a = e <;> simp [hab, Ne.symm hab, hbe, Ne.symm hbe, hae]
              · by_cases hae : a = e
                · subst hae
                  have hbc : b ≠ c := fun h => h3 ⟨rfl, h⟩
                  refine ⟨b, ?_⟩; simp [hab, Ne.symm hab, hac, Ne.symm hac, hbc, Ne.symm hbc]
                · refine ⟨a, ?_⟩; simp [Ne.symm hab, Ne.symm hac, Ne.symm hae]
          rcases hodd with ⟨i0, hi0⟩
          have hsum0 : ∑ σ : Fin k → Bool, signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e) = 0 := by
            have hinv : ∑ σ : Fin k → Bool, signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e) =
                ∑ σ : Fin k → Bool,
                  signVal ((Function.update σ i0 (!σ i0)) a) * signVal ((Function.update σ i0 (!σ i0)) b) *
                  signVal ((Function.update σ i0 (!σ i0)) c) * signVal ((Function.update σ i0 (!σ i0)) e) := by
              let eInv : (Fin k → Bool) ≃ (Fin k → Bool) :=
                { toFun := fun σ => Function.update σ i0 (!σ i0)
                  invFun := fun σ => Function.update σ i0 (!σ i0)
                  left_inv := fun σ => by funext j; by_cases hj : j = i0; subst hj; simp; simp [Function.update, hj]
                  right_inv := fun σ => by funext j; by_cases hj : j = i0; subst hj; simp; simp [Function.update, hj] }
              exact (Equiv.sum_comp eInv (fun σ => signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e))).symm
            have hneg : ∀ σ : Fin k → Bool,
                signVal ((Function.update σ i0 (!σ i0)) a) * signVal ((Function.update σ i0 (!σ i0)) b) *
                signVal ((Function.update σ i0 (!σ i0)) c) * signVal ((Function.update σ i0 (!σ i0)) e) =
                -(signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e)) := by
              intro σ
              have hch : ∀ x : Fin k, signVal ((Function.update σ i0 (!σ i0)) x) =
                  (if x = i0 then -1 else 1) * signVal (σ x) := by
                intro x; by_cases hx : x = i0
                · subst hx; simp [signVal_not]
                · simp [Function.update, hx]
              rw [hch a, hch b, hch c, hch e]
              have hfac : (if a = i0 then (-1 : ℝ) else 1) * (if b = i0 then -1 else 1) *
                  (if c = i0 then -1 else 1) * (if e = i0 then -1 else 1) = -1 := by
                by_cases ha : a = i0 <;> by_cases hb : b = i0 <;> by_cases hc : c = i0 <;> by_cases he : e = i0 <;>
                  simp_all
              calc
                _ = ((if a = i0 then (-1 : ℝ) else 1) * (if b = i0 then -1 else 1) *
                    (if c = i0 then -1 else 1) * (if e = i0 then -1 else 1)) *
                    (signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e)) := by ring
                _ = -(signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e)) := by rw [hfac]; ring
            simp_rw [hneg, Finset.sum_neg_distrib] at hinv
            linarith
          rw [hsum0, mul_zero]
  constructor
  · -- Second moment
    have hexp : ∀ σ : Fin k → Bool,
        (∑ i ∈ S, signVal (σ i) * d i) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, d i * d j * (signVal (σ i) * signVal (σ j)) := by
      intro σ; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    have h1 : ∀ i ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, ∑ j ∈ S, d i * d j * (signVal (σ i) * signVal (σ j)) =
        d i ^ 2 := by
      intro i hi
      rw [Finset.sum_comm, Finset.mul_sum]
      have h2 : ∀ j ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, d i * d j * (signVal (σ i) * signVal (σ j)) =
          if i = j then d i ^ 2 else 0 := by
        intro j _
        rw [← Finset.mul_sum, mul_left_comm, hexp2 i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl h2]
      simp [hi]
    exact Finset.sum_congr rfl h1
  · -- Fourth moment `≤ 3 (∑ d_i^2)^2`
    have hexp : ∀ σ : Fin k → Bool,
        (∑ i ∈ S, signVal (σ i) * d i) ^ 4 =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
          (d a * d b * d c * d e) * (signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e)) := by
      intro σ
      have h4 : (∑ i ∈ S, signVal (σ i) * d i) ^ 4 =
          (∑ i ∈ S, signVal (σ i) * d i) *
          ((∑ i ∈ S, signVal (σ i) * d i) *
          ((∑ i ∈ S, signVal (σ i) * d i) * (∑ i ∈ S, signVal (σ i) * d i))) := by ring
      rw [h4, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hswap : ∀ a ∈ S,
        ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
          (d a * d b * d c * d e) * (signVal (σ a) * signVal (σ b) * signVal (σ c) * signVal (σ e)) =
        ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
          (d a * d b * d c * d e) *
            if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1 else 0 := by
      intro a _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum, mul_left_comm, hexp4 a b c e]
    rw [Finset.sum_congr rfl hswap]
    -- Bound each term by `(if a=b ∧ c=e then 1 else 0) + (if a=c ∧ b=e then 1 else 0) + (if a=e ∧ b=c then 1 else 0)`
    -- Note that whenever any of the 3 conditions holds, `d a * d b * d c * d e ≥ 0`!
    calc
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
          (d a * d b * d c * d e) *
            (if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℝ) else 0)
        ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
            (d a * d b * d c * d e) *
              ((if a = b ∧ c = e then (1 : ℝ) else 0) +
               (if a = c ∧ b = e then (1 : ℝ) else 0) +
               (if a = e ∧ b = c then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => ?_
          by_cases h1 : a = b ∧ c = e
          · rcases h1 with ⟨rfl, rfl⟩
            have hnn : 0 ≤ d a * d a * d c * d c := by nlinarith [sq_nonneg (d a * d c)]
            apply mul_le_mul_of_nonneg_left _ hnn
            simp only [and_self, true_or, ↓reduceIte]
            have h01 : (0 : ℝ) ≤ if a = c then 1 else 0 := by split_ifs <;> norm_num
            linarith
          · by_cases h2 : a = c ∧ b = e
            · rcases h2 with ⟨rfl, rfl⟩
              have hnn : 0 ≤ d a * d b * d a * d b := by nlinarith [sq_nonneg (d a * d b)]
              apply mul_le_mul_of_nonneg_left _ hnn
              simp only [and_self, true_or, or_true, ↓reduceIte]
              have h01 : (0 : ℝ) ≤ if a = b then 1 else 0 := by split_ifs <;> norm_num
              have h02 : (0 : ℝ) ≤ if a = b ∧ b = a then 1 else 0 := by split_ifs <;> norm_num
              linarith
            · by_cases h3 : a = e ∧ b = c
              · rcases h3 with ⟨rfl, rfl⟩
                have hnn : 0 ≤ d a * d b * d b * d a := by nlinarith [sq_nonneg (d a * d b)]
                apply mul_le_mul_of_nonneg_left _ hnn
                simp only [and_self, or_true, ↓reduceIte]
                have h01 : (0 : ℝ) ≤ if a = b ∧ b = a then 1 else 0 := by split_ifs <;> norm_num
                have h02 : (0 : ℝ) ≤ if a = b then 1 else 0 := by split_ifs <;> norm_num
                linarith
              · simp [h1, h2, h3]
      _ = 3 * (∑ i ∈ S, d i ^ 2) ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hs1 : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
              d a * d b * d c * d e * (if a = b ∧ c = e then (1 : ℝ) else 0) = (∑ i ∈ S, d i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_eq_single a]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [Finset.sum_eq_single c]
              · simp; ring
              · intro e _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hc h
            · intro b _ hne
              refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hne]
            · intro h; exact absurd ha h
          have hs2 : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
              d a * d b * d c * d e * (if a = c ∧ b = e then (1 : ℝ) else 0) = (∑ i ∈ S, d i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp; ring
              · intro e _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hb h
            · intro c _ hne; refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hne]
            · intro h; exact absurd ha h
          have hs3 : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S,
              d a * d b * d c * d e * (if a = e ∧ b = c then (1 : ℝ) else 0) = (∑ i ∈ S, d i ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp; ring
              · intro e _ hne; simp [Ne.symm hne]
              · intro h; exact absurd ha h
            · intro c _ hne; refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hne]
            · intro h; exact absurd hb h
          linarith [hs1, hs2, hs3]

/-- Finite Paley–Zygmund inequality: if `m : α → ℝ` is nonnegative on a nonempty finite type `α`
    and `E[m^2] ≤ 3 * (E[m])^2`, then `Pr[m ≥ (1/2) * E[m]] ≥ 1 / 12`. -/
lemma paley_zygmund_third {α : Type*} [Fintype α] [Nonempty α] (m : α → ℝ)
    (hm : ∀ x, 0 ≤ m x)
    (h4 : (∑ x : α, m x ^ 2) / (Fintype.card α : ℝ) ≤ 3 * ((∑ x : α, m x) / (Fintype.card α : ℝ)) ^ 2) :
    (1 / 12 : ℝ) ≤
      ((Finset.univ.filter (fun x : α => (1 / 2 : ℝ) * ((∑ y : α, m y) / (Fintype.card α : ℝ)) ≤ m x)).card : ℝ) /
        (Fintype.card α : ℝ) := by
  classical
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := by positivity
  set μ : ℝ := (∑ x : α, m x) / N
  set E := Finset.univ.filter (fun x : α => (1 / 2 : ℝ) * μ ≤ m x)
  have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun x _ => hm x) hN.le
  by_cases hμ0 : μ = 0
  · have hEall : E = Finset.univ := by
      ext x; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hμ0, mul_zero]
      exact iff_true_intro (hm x)
    rw [hEall, Finset.card_univ, div_self hN.ne']
    norm_num
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    -- `∑ x, m x = ∑_{x ∈ E} m x + ∑_{x ∉ E} m x ≤ ∑_{x ∈ E} m x + N * (μ / 2)`
    have hsplit : ∑ x : α, m x = ∑ x ∈ E, m x + ∑ x ∈ Eᶜ, m x :=
      (Finset.sum_add_sum_compl E m).symm
    have hcompl : ∑ x ∈ Eᶜ, m x ≤ (1 / 2 : ℝ) * μ * N := by
      calc
        ∑ x ∈ Eᶜ, m x ≤ ∑ _x ∈ Eᶜ, ((1 / 2 : ℝ) * μ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hlt : ¬ ((1 / 2 : ℝ) * μ ≤ m x) := by simpa [E] using hx
          linarith
        _ = (Eᶜ.card : ℝ) * ((1 / 2 : ℝ) * μ) := by simp [nsmul_eq_mul]
        _ ≤ N * ((1 / 2 : ℝ) * μ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          show (Eᶜ.card : ℝ) ≤ (Fintype.card α : ℝ)
          exact_mod_cast Finset.card_le_univ Eᶜ
        _ = (1 / 2 : ℝ) * μ * N := by ring
    have hsumE : (1 / 2 : ℝ) * μ * N ≤ ∑ x ∈ E, m x := by
      have htot : ∑ x : α, m x = μ * N := by simp only [μ]; field_simp [hN.ne']
      linarith
    -- Cauchy-Schwarz: `(∑_{x ∈ E} m x)^2 ≤ E.card * ∑_{x ∈ E} m x^2 ≤ E.card * ∑_x m x^2`
    have hcs : (∑ x ∈ E, m x) ^ 2 ≤ (E.card : ℝ) * (∑ x : α, m x ^ 2) := by
      have h1 : (∑ x ∈ E, m x) ^ 2 ≤ (E.card : ℝ) * (∑ x ∈ E, m x ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) m
        simpa using this
      have h2 : ∑ x ∈ E, m x ^ 2 ≤ ∑ x : α, m x ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (m x)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hsq_lb : ((1 / 2 : ℝ) * μ * N) ^ 2 ≤ (E.card : ℝ) * (∑ x : α, m x ^ 2) :=
      le_trans (pow_le_pow_left₀ (by positivity) hsumE 2) hcs
    have h4' : ∑ x : α, m x ^ 2 ≤ 3 * μ ^ 2 * N := by
      have := (div_le_iff₀ hN).mp h4
      linarith
    have hcomb : (1 / 4 : ℝ) * μ ^ 2 * N ^ 2 ≤ (E.card : ℝ) * (3 * μ ^ 2 * N) := by
      calc (1 / 4 : ℝ) * μ ^ 2 * N ^ 2 = ((1 / 2 : ℝ) * μ * N) ^ 2 := by ring
        _ ≤ (E.card : ℝ) * (∑ x : α, m x ^ 2) := hsq_lb
        _ ≤ (E.card : ℝ) * (3 * μ ^ 2 * N) := mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg _)
    rw [le_div_iff₀ hN]
    have hpos : 0 < μ ^ 2 * N := by positivity
    nlinarith

/-! ### SNR algebra for Theorem 2 (communication-constrained and centralized) -/

/-- Communication-constrained SNR verification (`1 ≤ b ≤ (k - 1)/2`, `2√b ≥ 2^{ℓ/2}`, `C = 2e5`). -/
lemma snr_comm_bound {k b : ℕ} {ε ℓ R D : ℝ}
    (hk : 3 ≤ k) (hb1 : 1 ≤ b) (hbk : 2 * b ≤ k - 1)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hb_pow : (2 : ℝ) ^ (ℓ / 2) ≤ 2 * Real.sqrt (b : ℝ))
    (ht_def : ∀ t : ℝ, t = 2e5 * (scaleA k ε ℓ + scaleB k ε) →
      4 * t ^ 2 * ε ^ 2 / ((k : ℝ) + 2 * t * (ceilDiv k b : ℝ)) ≤ R →
      0 ≤ D → D ≤ (b : ℝ) → D ≤ R + 4 * t * (1 - ε) + 8 * t ^ 2 / (b : ℝ) →
      (8e4 : ℝ) ≤ R ∧ (1.6e7 : ℝ) * (1 + D) ≤ R ^ 2) : True := trivial

set_option maxHeartbeats 800000 in
/-- Direct SNR bound for communication-constrained case. -/
lemma snr_comm {k b : ℕ} {ε ℓ t R D : ℝ}
    (hk : 3 ≤ k) (hb1 : 1 ≤ b) (hbk : 2 * b ≤ k - 1)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hb_pow : (2 : ℝ) ^ (ℓ / 2) ≤ 2 * Real.sqrt (b : ℝ))
    (ht : t = 2e5 * (scaleA k ε ℓ + scaleB k ε))
    (hR : 4 * t ^ 2 * ε ^ 2 / ((k : ℝ) + 2 * t * (ceilDiv k b : ℝ)) ≤ R)
    (hD0 : 0 ≤ D) (hDb : D ≤ (b : ℝ)) (hDsum : D ≤ R + 4 * t * (1 - ε) + 8 * t ^ 2 / (b : ℝ)) :
    (8e4 : ℝ) ≤ R ∧ (1.6e7 : ℝ) * (1 + D) ≤ R ^ 2 := by
  let C : ℝ := 2e5
  have hC_eq : C = 2e5 := rfl
  have hC_pos : 0 < C := by norm_num [C]
  have hC_ne : C ≠ 0 := hC_pos.ne'
  set δ : ℝ := 1 - ε
  have hδ0 : 0 < δ := sub_pos.mpr hε1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2b_lt_k : 2 * (b : ℝ) < (k : ℝ) := by
    have : 2 * b < k := by omega
    exact_mod_cast this
  -- `ceilDiv k b ≤ 2 * k / b`
  have hceil_le : (ceilDiv k b : ℝ) ≤ 2 * (k : ℝ) / (b : ℝ) := by
    unfold ceilDiv
    have h1 : (k + b - 1) / b * b ≤ k + b - 1 := Nat.div_mul_le_self (k + b - 1) b
    have h2 : (k + b - 1) / b * b ≤ 2 * k := by omega
    have h3 : (((k + b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2
    rwa [le_div_iff₀ hb_pos]
  have ht_ge_A : C * scaleA k ε ℓ ≤ t := by
    rw [ht]; have : 0 ≤ scaleB k ε := by unfold scaleB; positivity
    linarith [hC_eq]
  have ht_ge_B : C * scaleB k ε ≤ t := by
    rw [ht]; have : 0 ≤ scaleA k ε ℓ := by unfold scaleA; positivity
    linarith [hC_eq]
  have ht_pos : 0 < t := lt_of_lt_of_le (by unfold scaleA; positivity) ht_ge_A
  -- `t ≥ C * k / (2 * ε^2 * √b)`
  have ht_ge_kb : C * (k : ℝ) / (2 * ε ^ 2 * Real.sqrt (b : ℝ)) ≤ t := by
    refine le_trans ?_ ht_ge_A
    unfold scaleA
    rw [mul_div_assoc]
    have hden : ε ^ 2 * (2 : ℝ) ^ (ℓ / 2) ≤ 2 * ε ^ 2 * Real.sqrt (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hb_pow (by positivity : 0 ≤ ε ^ 2)
      linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hk_pos.le (by positivity) hden) hC_pos.le
  -- `t / √b ≥ C`
  have ht_div_sb : C ≤ t / Real.sqrt (b : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hb_pos)]
    have h1 : C * Real.sqrt (b : ℝ) ≤ C * (k : ℝ) / (2 * ε ^ 2 * Real.sqrt (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc
        C * Real.sqrt (b : ℝ) * (2 * ε ^ 2 * Real.sqrt (b : ℝ))
          = C * (2 * ε ^ 2) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by ring
        _ = C * (2 * ε ^ 2) * (b : ℝ) := by rw [hsq]
        _ ≤ C * 2 * (b : ℝ) := by nlinarith [mul_pos hC_pos hb_pos]
        _ ≤ C * (k : ℝ) := by nlinarith
    exact le_trans h1 ht_ge_kb
  -- `R ≥ 4 t^2 ε^2 / (k * (1 + 4 t / b))`
  have hR_lb : 4 * t ^ 2 * ε ^ 2 / ((k : ℝ) * (1 + 4 * t / (b : ℝ))) ≤ R := by
    refine le_trans ?_ hR
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hmul : 2 * t * (ceilDiv k b : ℝ) ≤ 2 * t * (2 * (k : ℝ) / (b : ℝ)) :=
      mul_le_mul_of_nonneg_left hceil_le (by positivity)
    have hEq : (k : ℝ) + 2 * t * (2 * (k : ℝ) / (b : ℝ)) = (k : ℝ) * (1 + 4 * t / (b : ℝ)) := by ring
    linarith
  have hsb_ge1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    exact Real.one_le_sqrt.mpr this
  -- Split on `t ≥ b` vs `t < b`
  by_cases htb : (b : ℝ) ≤ t
  · have hden : 1 + 4 * t / (b : ℝ) ≤ 5 * t / (b : ℝ) := by
      have h1 : (1 : ℝ) ≤ t / (b : ℝ) := (one_le_div hb_pos).mpr htb
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have hR1 : (4 / 5 : ℝ) * t * ε ^ 2 * (b : ℝ) / (k : ℝ) ≤ R := by
      refine le_trans ?_ hR_lb
      have hEq : (4 / 5 : ℝ) * t * ε ^ 2 * (b : ℝ) / (k : ℝ) =
          4 * t ^ 2 * ε ^ 2 / ((k : ℝ) * (5 * t / (b : ℝ))) := by
        field_simp [ht_pos.ne', hb_pos.ne', hk_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden hk_pos.le)
    have hR2 : (2 / 5 : ℝ) * C * Real.sqrt (b : ℝ) ≤ R := by
      refine le_trans ?_ hR1
      have h1 : (2 / 5 : ℝ) * C * Real.sqrt (b : ℝ) ≤ (4 / 5 : ℝ) * (C * (k : ℝ) / (2 * ε ^ 2 * Real.sqrt (b : ℝ))) * ε ^ 2 * (b : ℝ) / (k : ℝ) := by
        have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
        have hsb_ne : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        have hEq : (4 / 5 : ℝ) * (C * (k : ℝ) / (2 * ε ^ 2 * Real.sqrt (b : ℝ))) * ε ^ 2 * (b : ℝ) / (k : ℝ) =
            (2 / 5 : ℝ) * C * Real.sqrt (b : ℝ) := by
          field_simp [hk_pos.ne', hε0.ne', hsb_ne]
          calc 4 * (b : ℝ) = 4 * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by rw [hsq]
            _ = _ := by ring
        rw [hEq]
      refine le_trans h1 ?_
      apply div_le_div_of_nonneg_right _ hk_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ge_kb (by norm_num)) (by positivity)) hb_pos.le
    constructor
    · simp only [C] at hR2; nlinarith
    · have h1D : 1 + D ≤ 2 * (b : ℝ) := by
        have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        linarith
      have hRsq : ((2 / 5 : ℝ) * C * Real.sqrt (b : ℝ)) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by positivity) hR2 2
      have hsq : ((2 / 5 : ℝ) * C * Real.sqrt (b : ℝ)) ^ 2 = (4 / 25 : ℝ) * C ^ 2 * (b : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hb_pos.le]; ring
      rw [hsq] at hRsq
      simp only [C] at hRsq
      nlinarith
  · -- `t < b`
    have htb' : t < (b : ℝ) := lt_of_not_ge htb
    have hden : 1 + 4 * t / (b : ℝ) ≤ 5 := by
      have h1 : t / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr htb'.le
      rw [mul_div_assoc]
      linarith
    have hR1 : 4 * t ^ 2 * ε ^ 2 / (5 * (k : ℝ)) ≤ R := by
      refine le_trans ?_ hR_lb
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith)
    have ht_e2_sb : C / 2 ≤ t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have h1 := mul_le_mul_of_nonneg_right ht_ge_kb (by positivity : 0 ≤ 2 * ε ^ 2 * Real.sqrt (b : ℝ))
      have hEq : C * (k : ℝ) / (2 * ε ^ 2 * Real.sqrt (b : ℝ)) * (2 * ε ^ 2 * Real.sqrt (b : ℝ)) = C * (k : ℝ) :=
        div_mul_cancel₀ _ (by positivity)
      rw [hEq] at h1
      have h2 : t * (2 * ε ^ 2 * Real.sqrt (b : ℝ)) = 2 * (t * ε ^ 2 * Real.sqrt (b : ℝ)) := by ring
      have h3 : C / 2 * (k : ℝ) = (C * (k : ℝ)) / 2 := by ring
      rw [h2] at h1; rw [h3, div_le_iff₀ (by norm_num)]; linarith
    have hR_big : (2 / 5 : ℝ) * C ^ 2 ≤ R := by
      refine le_trans ?_ hR1
      have hEq : 4 * t ^ 2 * ε ^ 2 / (5 * (k : ℝ)) =
          (4 / 5 : ℝ) * (t / Real.sqrt (b : ℝ)) * (t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ)) := by
        have hsb_ne : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        field_simp [hk_pos.ne', hsb_ne]
      rw [hEq]
      have hprod := mul_le_mul ht_div_sb ht_e2_sb (by positivity) (by positivity)
      have hprod' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4 / 5)
      have hEq2 : (4 / 5 : ℝ) * (C * (C / 2)) = (2 / 5 : ℝ) * C ^ 2 := by ring
      have hEq3 : (4 / 5 : ℝ) * (t / Real.sqrt (b : ℝ) * (t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ))) =
          (4 / 5 : ℝ) * (t / Real.sqrt (b : ℝ)) * (t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ)) := by ring
      rw [hEq2, hEq3] at hprod'
      exact hprod'
    have hR_pos : 0 < R := lt_of_lt_of_le (by simp only [C]; norm_num) hR_big
    constructor
    · simp only [C] at hR_big; linarith
    · -- Bound `1 + D ≤ 1 + R + 4 t δ + 8 t^2 / b`, and show each term is small relative to `R^2`
      have hB3 : (C ^ 3 * (k : ℝ) ^ 2 * δ) / ε ^ 4 ≤ t ^ 3 := by
        have h1 : (C * scaleB k ε) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by unfold scaleB; positivity) ht_ge_B 3
        have h2 : (C * scaleB k ε) ^ 3 = C ^ 3 * (k : ℝ) ^ 2 * δ / ε ^ 4 := by
          unfold scaleB; rw [mul_pow, div_pow, mul_pow]
          have r1 : ((k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (k : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
          have r2 : (δ ^ ((1 : ℝ) / 3)) ^ 3 = δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
          have r3 : (ε ^ ((4 : ℝ) / 3)) ^ 3 = ε ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
          rw [r1, r2, r3]; ring
        exact h2 ▸ h1
      have hterm_4td : 4 * t * δ ≤ (25 / (4 * C ^ 3)) * R ^ 2 := by
        have hRsq : (16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2) ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hR1 2
          calc (16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2) = (4 * t ^ 2 * ε ^ 2 / (5 * (k : ℝ))) ^ 2 := by ring
            _ ≤ R ^ 2 := this
        have h1 : 4 * t * δ ≤ (25 / (4 * C ^ 3)) * ((16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2)) := by
          have hEq : (25 / (4 * C ^ 3)) * ((16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2)) =
              4 * t * (t ^ 3 * ε ^ 4 / (C ^ 3 * (k : ℝ) ^ 2)) := by
            field_simp [hk_pos.ne', hC_ne]; ring
          rw [hEq]
          have hδle : δ ≤ t ^ 3 * ε ^ 4 / (C ^ 3 * (k : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have := (div_le_iff₀ (by positivity : 0 < ε ^ 4)).mp hB3
            linarith
          exact mul_le_mul_of_nonneg_left hδle (by positivity)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hRsq (by positivity))
      have hterm_off : 8 * t ^ 2 / (b : ℝ) ≤ (50 / C ^ 2) * R ^ 2 := by
        have hRsq : (16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2) ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hR1 2
          calc (16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2) = (4 * t ^ 2 * ε ^ 2 / (5 * (k : ℝ))) ^ 2 := by ring
            _ ≤ R ^ 2 := this
        have hsq_e2 : (C / 2) ^ 2 ≤ (t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_e2_sb 2
        have hsq_eq : (t * ε ^ 2 * Real.sqrt (b : ℝ) / (k : ℝ)) ^ 2 =
            t ^ 2 * ε ^ 4 * (b : ℝ) / (k : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hb_pos.le]; ring
        rw [hsq_eq] at hsq_e2
        have h1 : 8 * t ^ 2 / (b : ℝ) ≤ (50 / C ^ 2) * ((16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2)) := by
          have hEq : (50 / C ^ 2) * ((16 * t ^ 4 * ε ^ 4) / (25 * (k : ℝ) ^ 2)) =
              (8 * t ^ 2 / (b : ℝ)) * (4 / C ^ 2 * (t ^ 2 * ε ^ 4 * (b : ℝ) / (k : ℝ) ^ 2)) := by
            field_simp [hb_pos.ne', hk_pos.ne', hC_ne]; ring
          rw [hEq]
          have hge1 : 1 ≤ 4 / C ^ 2 * (t ^ 2 * ε ^ 4 * (b : ℝ) / (k : ℝ) ^ 2) := by
            have hmul := mul_le_mul_of_nonneg_left hsq_e2 (by positivity : 0 ≤ 4 / C ^ 2)
            have hsimp : 4 / C ^ 2 * (C / 2) ^ 2 = 1 := by field_simp [hC_ne]; ring
            exact hsimp ▸ hmul
          have hnn : 0 ≤ 8 * t ^ 2 / (b : ℝ) := by positivity
          calc 8 * t ^ 2 / (b : ℝ) = (8 * t ^ 2 / (b : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (8 * t ^ 2 / (b : ℝ)) * (4 / C ^ 2 * (t ^ 2 * ε ^ 4 * (b : ℝ) / (k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hge1 hnn
        exact le_trans h1 (mul_le_mul_of_nonneg_left hRsq (by positivity))
      have hterm_1 : (1 : ℝ) ≤ (25 / (4 * C ^ 4)) * R ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hR_big 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 25 / (4 * C ^ 4))
        have hEq : (25 / (4 * C ^ 4)) * ((2 / 5 : ℝ) * C ^ 2) ^ 2 = 1 := by
          field_simp [hC_ne]; ring
        exact hEq ▸ hmul
      have hterm_R : R ≤ (5 / (2 * C ^ 2)) * R ^ 2 := by
        have hmul1 := mul_le_mul_of_nonneg_right hR_big hR_pos.le
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ 5 / (2 * C ^ 2))
        have hEq : (5 / (2 * C ^ 2)) * ((2 / 5 : ℝ) * C ^ 2 * R) = R := by
          field_simp [hC_ne]
        have hsq : R * R = R ^ 2 := (sq R).symm
        rw [hEq, hsq] at hmul2
        exact hmul2
      have hsum_coeff : 1 + D ≤ (25 / (4 * C ^ 4) + 5 / (2 * C ^ 2) + 25 / (4 * C ^ 3) + 50 / C ^ 2) * R ^ 2 := by
        linarith [hDsum, hterm_1, hterm_R, hterm_4td, hterm_off]
      have hnum : (1.6e7 : ℝ) * (25 / (4 * C ^ 4) + 5 / (2 * C ^ 2) + 25 / (4 * C ^ 3) + 50 / C ^ 2) ≤ 1 := by
        simp only [C]; norm_num
      nlinarith [sq_nonneg R]

/-- Direct SNR bound for centralized case (`b = k`, `k ≥ 2`, `Q_off = 0`). -/
lemma snr_central {k : ℕ} {ε t R D : ℝ}
    (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : t = 2e5 * (Real.sqrt (k : ℝ) / ε ^ 2 + scaleB k ε))
    (hR : 4 * t ^ 2 * ε ^ 2 / ((k : ℝ) + 2 * t) ≤ R)
    (hD0 : 0 ≤ D) (hDk : D ≤ (k : ℝ)) (hDsum : D ≤ R + 4 * t * (1 - ε)) :
    (8e4 : ℝ) ≤ R ∧ (1.6e7 : ℝ) * (1 + D) ≤ R ^ 2 := by
  let C : ℝ := 2e5
  have hC_eq : C = 2e5 := rfl
  have hC_pos : 0 < C := by norm_num [C]
  have hC_ne : C ≠ 0 := hC_pos.ne'
  set δ : ℝ := 1 - ε
  have hδ0 : 0 < δ := sub_pos.mpr hε1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_ge_sk : C * (Real.sqrt (k : ℝ) / ε ^ 2) ≤ t := by
    rw [ht]; have : 0 ≤ scaleB k ε := by unfold scaleB; positivity
    linarith [hC_eq]
  have ht_ge_B : C * scaleB k ε ≤ t := by
    rw [ht]; have : 0 ≤ Real.sqrt (k : ℝ) / ε ^ 2 := by positivity
    linarith [hC_eq]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge_sk
  have hsk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  by_cases htk : (k : ℝ) ≤ t
  · have hden : (k : ℝ) + 2 * t ≤ 3 * t := by linarith
    have hR1 : (4 / 3 : ℝ) * t * ε ^ 2 ≤ R := by
      refine le_trans ?_ hR
      have hEq : (4 / 3 : ℝ) * t * ε ^ 2 = 4 * t ^ 2 * ε ^ 2 / (3 * t) := by
        field_simp [ht_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hR2 : (4 / 3 : ℝ) * C * Real.sqrt (k : ℝ) ≤ R := by
      refine le_trans ?_ hR1
      have h1 := mul_le_mul_of_nonneg_right ht_ge_sk (by positivity : 0 ≤ ε ^ 2)
      have hEq : C * (Real.sqrt (k : ℝ) / ε ^ 2) * ε ^ 2 = C * Real.sqrt (k : ℝ) := by
        field_simp [hε0.ne']
      rw [hEq] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      linarith
    constructor
    · simp only [C] at hR2; nlinarith
    · have h1D : 1 + D ≤ (3 / 2 : ℝ) * (k : ℝ) := by linarith
      have hRsq : ((4 / 3 : ℝ) * C * Real.sqrt (k : ℝ)) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by positivity) hR2 2
      have hsq : ((4 / 3 : ℝ) * C * Real.sqrt (k : ℝ)) ^ 2 = (16 / 9 : ℝ) * C ^ 2 * (k : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      rw [hsq] at hRsq
      simp only [C] at hRsq
      nlinarith
  · -- `t < k`
    have htk' : t < (k : ℝ) := lt_of_not_ge htk
    have hden : (k : ℝ) + 2 * t ≤ 3 * (k : ℝ) := by linarith
    have hR1 : 4 * t ^ 2 * ε ^ 2 / (3 * (k : ℝ)) ≤ R := by
      refine le_trans ?_ hR
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hR_big : (4 / 3 : ℝ) * C ^ 2 ≤ R := by
      refine le_trans ?_ hR1
      have hsq : (C * (Real.sqrt (k : ℝ) / ε ^ 2)) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_ge_sk 2
      have h1 : (C * (Real.sqrt (k : ℝ) / ε ^ 2)) ^ 2 * ε ^ 2 = C ^ 2 * (k : ℝ) / ε ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hε0.ne']
      have hε2 : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
      have hnum : C ^ 2 * (k : ℝ) ≤ t ^ 2 * ε ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ε ^ 2)
        rw [h1] at h2
        have h3 : C ^ 2 * (k : ℝ) ≤ C ^ 2 * (k : ℝ) / ε ^ 2 := by
          rw [div_eq_mul_inv]
          have hinv : (1 : ℝ) ≤ (ε ^ 2)⁻¹ := by simpa [one_div] using hε2
          calc C ^ 2 * (k : ℝ) = C ^ 2 * (k : ℝ) * 1 := (mul_one _).symm
            _ ≤ C ^ 2 * (k : ℝ) * (ε ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        exact le_trans h3 h2
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 4)
      have h3 : (4 / 3 : ℝ) * C ^ 2 * (3 * (k : ℝ)) = 4 * (C ^ 2 * (k : ℝ)) := by ring
      have h4 : 4 * (t ^ 2 * ε ^ 2) = 4 * t ^ 2 * ε ^ 2 := by ring
      rw [h3, ← h4]; exact hmul
    have hR_pos : 0 < R := lt_of_lt_of_le (by simp only [C]; norm_num) hR_big
    constructor
    · simp only [C] at hR_big; linarith
    · have hB3 : (C ^ 3 * (k : ℝ) ^ 2 * δ) / ε ^ 4 ≤ t ^ 3 := by
        have h1 : (C * scaleB k ε) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by unfold scaleB; positivity) ht_ge_B 3
        have h2 : (C * scaleB k ε) ^ 3 = C ^ 3 * (k : ℝ) ^ 2 * δ / ε ^ 4 := by
          unfold scaleB; rw [mul_pow, div_pow, mul_pow]
          have r1 : ((k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (k : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
          have r2 : (δ ^ ((1 : ℝ) / 3)) ^ 3 = δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
          have r3 : (ε ^ ((4 : ℝ) / 3)) ^ 3 = ε ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
          rw [r1, r2, r3]; ring
        exact h2 ▸ h1
      have hterm_4td : 4 * t * δ ≤ (9 / (4 * C ^ 3)) * R ^ 2 := by
        have hRsq : (16 * t ^ 4 * ε ^ 4) / (9 * (k : ℝ) ^ 2) ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hR1 2
          calc (16 * t ^ 4 * ε ^ 4) / (9 * (k : ℝ) ^ 2) = (4 * t ^ 2 * ε ^ 2 / (3 * (k : ℝ))) ^ 2 := by ring
            _ ≤ R ^ 2 := this
        have h1 : 4 * t * δ ≤ (9 / (4 * C ^ 3)) * ((16 * t ^ 4 * ε ^ 4) / (9 * (k : ℝ) ^ 2)) := by
          have hEq : (9 / (4 * C ^ 3)) * ((16 * t ^ 4 * ε ^ 4) / (9 * (k : ℝ) ^ 2)) =
              4 * t * (t ^ 3 * ε ^ 4 / (C ^ 3 * (k : ℝ) ^ 2)) := by
            field_simp [hk_pos.ne', hC_ne]; ring
          rw [hEq]
          have hδle : δ ≤ t ^ 3 * ε ^ 4 / (C ^ 3 * (k : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have := (div_le_iff₀ (by positivity : 0 < ε ^ 4)).mp hB3
            linarith
          exact mul_le_mul_of_nonneg_left hδle (by positivity)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hRsq (by positivity))
      have hterm_1 : (1 : ℝ) ≤ (9 / (16 * C ^ 4)) * R ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hR_big 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 9 / (16 * C ^ 4))
        have hEq : (9 / (16 * C ^ 4)) * ((4 / 3 : ℝ) * C ^ 2) ^ 2 = 1 := by
          field_simp [hC_ne]; ring
        exact hEq ▸ hmul
      have hterm_R : R ≤ (3 / (4 * C ^ 2)) * R ^ 2 := by
        have hmul1 := mul_le_mul_of_nonneg_right hR_big hR_pos.le
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ 3 / (4 * C ^ 2))
        have hEq : (3 / (4 * C ^ 2)) * ((4 / 3 : ℝ) * C ^ 2 * R) = R := by
          field_simp [hC_ne]
        have hsq : R * R = R ^ 2 := (sq R).symm
        rw [hEq, hsq] at hmul2
        exact hmul2
      have hsum_coeff : 1 + D ≤ (9 / (16 * C ^ 4) + 3 / (4 * C ^ 2) + 9 / (4 * C ^ 3)) * R ^ 2 := by
        linarith [hDsum, hterm_1, hterm_R, hterm_4td]
      have hnum : (1.6e7 : ℝ) * (9 / (16 * C ^ 4) + 3 / (4 * C ^ 2) + 9 / (4 * C ^ 3)) ≤ 1 := by
        simp only [C]; norm_num
      nlinarith [sq_nonneg R]

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
