import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.SymplecticUnionExact
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.ScalarWaterFilling
import Mathlib.Analysis.Calculus.MeanValue

/-! Main Result of Section IV (parts 1–3) and the concrete `(49, 63, 3969; 126 vs. 130)` example:
both the water-filling lower bound and the linear padding upper bound of Theorem 1 are attained by
pairs of graphs with identical individual and product capacities, and their ratio is unbounded. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known

/-- Product excess `R = (2^m + 1) / (2m + 1)` of the symplectic pair `(Σ_mᶜ, Σ_m)`. -/
noncomputable def sympR (m : ℕ) : ℝ := (sympC m : ℝ) / (sympB m : ℝ)

/-- First factor `G_p = a^{q - p} · Σ_mᶜ^{⊠ p}` in the Main Result of Section IV. -/
def symplecticFamilyG (m q p : ℕ) :
    SimpleGraph (Fin (sympA m ^ (q - p)) × (Fin p → SymplecticVert m)) :=
  copyUnion (sympA m ^ (q - p)) (strongPower (symplecticGraph m)ᶜ p)

/-- Second factor `H = l · Σ_m` in the Main Result of Section IV. -/
def symplecticFamilyH (m l : ℕ) : SimpleGraph (Fin l × SymplecticVert m) :=
  copyUnion l (symplecticGraph m)

lemma one_lt_sympR {m : ℕ} (hm : 3 ≤ m) : 1 < sympR m := by
  dsimp [sympR]
  have hb : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  rw [one_lt_div hb]
  exact_mod_cast sympB_lt_sympC hm

lemma sympA_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ sympA m := by
  dsimp [sympA]
  have : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-- Equal individual and product capacities for all `1 ≤ p ≤ q`:
`Θ(G_p) = s`, `Θ(H) = L`, `Θ(G_p ⊠ H) = s L R` where `s = a^q` and `L = l b`. -/
theorem symplectic_family_capacities {m q l p : ℕ}
    (hm : 3 ≤ m) (hl : 1 ≤ l) (hp : 1 ≤ p) (hpq : p ≤ q) :
    let s : ℝ := (sympA m : ℝ) ^ q
    let L : ℝ := (l : ℝ) * (sympB m : ℝ)
    shannonCapacity (symplecticFamilyG m q p) = s ∧
    shannonCapacity (symplecticFamilyH m l) = L ∧
    shannonCapacity (strongProd (symplecticFamilyG m q p) (symplecticFamilyH m l)) =
      s * L * sympR m := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hk : 1 ≤ sympA m ^ (q - p) := Nat.one_le_pow _ _ (sympA_pos hm1)
  have h := symplectic_union_individual_capacities hm2 hk hl hp
  have hs : ((sympA m ^ (q - p) : ℕ) : ℝ) * (sympA m : ℝ) ^ p = (sympA m : ℝ) ^ q := by
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hpq]
  have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  dsimp only [symplecticFamilyG, symplecticFamilyH]
  refine ⟨h.1.trans hs, h.2.1, ?_⟩
  rw [h.2.2, hs]
  dsimp [sympR]
  field_simp [hbpos.ne']

/-- Monotonicity of `Θ(G_p ⊔ H)` in `p` for `1 ≤ p₁ ≤ p₂ ≤ q`. -/
theorem symplectic_family_union_mono {m q l p₁ p₂ : ℕ}
    (hm : 3 ≤ m) (hl : 1 ≤ l) (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂q : p₂ ≤ q) :
    shannonCapacity (disjointUnionGraph (symplecticFamilyG m q p₁) (symplecticFamilyH m l)) ≤
    shannonCapacity (disjointUnionGraph (symplecticFamilyG m q p₂) (symplecticFamilyH m l)) := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hp₂ : 1 ≤ p₂ := hp₁.trans hp₁₂
  have hk₁ : 1 ≤ sympA m ^ (q - p₁) := Nat.one_le_pow _ _ (sympA_pos hm1)
  have hk₂ : 1 ≤ sympA m ^ (q - p₂) := Nat.one_le_pow _ _ (sympA_pos hm1)
  obtain ⟨_, τ₂, hτ₂_mem, _, hcap₂⟩ := symplectic_union_capacity_exact hm2 hk₂ hl hp₂
  obtain ⟨_, τ₁, hτ₁_mem, hτ₁_min, hcap₁⟩ := symplectic_union_capacity_exact hm2 hk₁ hl hp₁
  dsimp only [symplecticFamilyG, symplecticFamilyH]
  rw [hcap₁, hcap₂]
  refine (hτ₁_min hτ₂_mem).trans ?_
  dsimp [unionObjective]
  have hs₁ : ((sympA m ^ (q - p₁) : ℕ) : ℝ) * (sympA m : ℝ) ^ p₁ = (sympA m : ℝ) ^ q := by
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (hp₁₂.trans hp₂q)]
  have hs₂ : ((sympA m ^ (q - p₂) : ℕ) : ℝ) * (sympA m : ℝ) ^ p₂ = (sympA m : ℝ) ^ q := by
    rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hp₂q]
  rw [hs₁, hs₂]
  have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  have hτ₂pos : 0 < τ₂ := hbpos.trans_le hτ₂_mem.1
  have hratio : 1 ≤ (sympC m : ℝ) / τ₂ := (one_le_div hτ₂pos).2 hτ₂_mem.2
  have hpow : ((sympC m : ℝ) / τ₂) ^ p₁ ≤ ((sympC m : ℝ) / τ₂) ^ p₂ :=
    pow_le_pow_right₀ hratio hp₁₂
  linarith [mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg (sympA m)) q)]

/-- General Part 1: for all `m ≥ 2` and `k, l ≥ 1`, the pair `(k · Σ_mᶜ^{⊠ 1}, l · Σ_m)`
attains the water-filling lower bound of Theorem 1. -/
theorem symplectic_union_attains_lower_bound_general {m k l : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {t : ℝ} (ht : 1 ≤ t)
    (htp : max ((k : ℝ) * (sympA m : ℝ)) t * max ((l : ℝ) * (sympB m : ℝ)) t =
      ((k : ℝ) * (sympA m : ℝ)) * (l : ℝ) * (sympC m : ℝ)) :
    shannonCapacity (disjointUnionGraph
      (copyUnion k (strongPower (symplecticGraph m)ᶜ 1))
      (copyUnion l (symplecticGraph m))) =
      max ((k : ℝ) * (sympA m : ℝ)) t + max ((l : ℝ) * (sympB m : ℝ)) t := by
  have hm1 : 1 ≤ m := by omega
  let s : ℝ := (k : ℝ) * (sympA m : ℝ)
  let L : ℝ := (l : ℝ) * (sympB m : ℝ)
  let b : ℝ := sympB m
  let c : ℝ := sympC m
  have hbpos : 0 < b := by dsimp [b, sympB]; positivity
  have hcpos : 0 < c := by dsimp [c, sympC]; positivity
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs1 : 1 ≤ s := by
    have ha : (1 : ℝ) ≤ sympA m := Nat.cast_le.mpr (sympA_pos hm1)
    have hk1 : (1 : ℝ) ≤ k := Nat.cast_le.mpr hk
    dsimp [s]; nlinarith
  have hL1 : 1 ≤ L := by
    have hb1 : (1 : ℝ) ≤ b := by dsimp [b, sympB]; exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
    have hl1 : (1 : ℝ) ≤ l := Nat.cast_le.mpr hl
    dsimp [L]; nlinarith
  obtain ⟨_, τ₀, hτ₀_mem, hτ₀_min, hcap⟩ := symplectic_union_capacity_exact hm hk hl (le_refl 1)
  rw [hcap]
  apply le_antisymm
  · -- Upper bound: evaluate unionObjective at τ₁ := max L t / l ∈ [b, c]
    let τ₁ : ℝ := max L t / (l : ℝ)
    have hτ₁_ge : b ≤ τ₁ := by
      dsimp [τ₁]
      rw [le_div_iff₀ hlpos]
      simp [L, b, mul_comm]
    have hτ₁_le : τ₁ ≤ c := by
      dsimp [τ₁]
      rw [div_le_iff₀ hlpos]
      have hspos : 0 < s := zero_lt_one.trans_le hs1
      have hxmax : s ≤ max s t := le_max_left s t
      have hprod : s * max L t ≤ s * (c * (l : ℝ)) := by
        calc s * max L t
            ≤ max s t * max L t := mul_le_mul_of_nonneg_right hxmax (by positivity)
          _ = s * (l : ℝ) * c := htp
          _ = s * (c * (l : ℝ)) := by ring
      exact le_of_mul_le_mul_left hprod hspos
    have hval : unionObjective m k l 1 τ₁ = max s t + max L t := by
      dsimp [unionObjective, τ₁]
      rw [pow_one, pow_one]
      have hmaxLpos : 0 < max L t := zero_lt_one.trans_le (hL1.trans (le_max_left L t))
      have h1 : (l : ℝ) * (max L t / (l : ℝ)) = max L t := mul_div_cancel₀ _ hlpos.ne'
      have h2 : (k : ℝ) * (sympA m : ℝ) * (c / (max L t / (l : ℝ))) = max s t := by
        have hmul : (k : ℝ) * (sympA m : ℝ) * (c / (max L t / (l : ℝ))) * max L t =
            max s t * max L t := by
          rw [htp]
          field_simp [hlpos.ne', hmaxLpos.ne']
          rfl
        exact mul_right_cancel₀ hmaxLpos.ne' hmul
      linarith
    exact (hτ₀_min ⟨hτ₁_ge, hτ₁_le⟩).trans_eq hval
  · -- Lower bound: apply Lemma 2 (`water_level_minimizes_sum`) on Bool
    have hτ₀pos : 0 < τ₀ := hbpos.trans_le hτ₀_mem.1
    let aFun : Bool → ℝ := fun idx => match idx with | false => s | true => L
    let xFun : Bool → ℝ := fun idx => match idx with
      | false => s * (c / τ₀)
      | true => (l : ℝ) * τ₀
    have haFun : ∀ idx, 1 ≤ aFun idx := by
      intro idx; cases idx <;> simp [aFun, hs1, hL1]
    have hxFun : ∀ idx, aFun idx ≤ xFun idx := by
      intro idx
      cases idx
      · dsimp [aFun, xFun]
        have h1 : 1 ≤ c / τ₀ := (one_le_div hτ₀pos).2 hτ₀_mem.2
        exact le_mul_of_one_le_right (by positivity) h1
      · dsimp [aFun, xFun, L]
        exact mul_le_mul_of_nonneg_left hτ₀_mem.1 hlpos.le
    have htp' : (∏ idx : Bool, max (aFun idx) t) = s * (l : ℝ) * c := by
      simp only [Fintype.prod_bool, aFun]
      rw [mul_comm]
      exact htp
    have hp' : s * (l : ℝ) * c ≤ ∏ idx : Bool, xFun idx := by
      simp only [Fintype.prod_bool, xFun]
      have heq : (l : ℝ) * τ₀ * (s * (c / τ₀)) = s * (l : ℝ) * c := by
        field_simp [hτ₀pos.ne']
      linarith
    have hmin := water_level_minimizes_sum aFun xFun haFun hxFun ht htp' hp'
    simp only [Fintype.sum_bool, aFun, xFun] at hmin
    dsimp [unionObjective]
    rw [pow_one, pow_one]
    linarith

/-- Main Result, Part 1: `Θ(G_1 ⊔ H)` equals the water-filling lower bound of Theorem 1. -/
theorem symplectic_union_attains_lower_bound {m q l : ℕ}
    (hm : 3 ≤ m) (hq : 1 ≤ q) (hl : 1 ≤ l)
    {t : ℝ} (ht : 1 ≤ t)
    (htp : max ((sympA m : ℝ) ^ q) t * max ((l : ℝ) * (sympB m : ℝ)) t =
      (sympA m : ℝ) ^ q * ((l : ℝ) * (sympB m : ℝ)) * sympR m) :
    shannonCapacity (disjointUnionGraph (symplecticFamilyG m q 1) (symplecticFamilyH m l)) =
      max ((sympA m : ℝ) ^ q) t + max ((l : ℝ) * (sympB m : ℝ)) t := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hk : 1 ≤ sympA m ^ (q - 1) := Nat.one_le_pow _ _ (sympA_pos hm1)
  have hs : ((sympA m ^ (q - 1) : ℕ) : ℝ) * (sympA m : ℝ) = (sympA m : ℝ) ^ q := by
    rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hq]
  have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
  have htp' : max (((sympA m ^ (q - 1) : ℕ) : ℝ) * (sympA m : ℝ)) t *
      max ((l : ℝ) * (sympB m : ℝ)) t =
      (((sympA m ^ (q - 1) : ℕ) : ℝ) * (sympA m : ℝ)) * (l : ℝ) * (sympC m : ℝ) := by
    rw [hs, htp]
    dsimp [sympR]
    field_simp [hbpos.ne']
  have hres := symplectic_union_attains_lower_bound_general hm2 hk hl ht htp'
  simpa only [symplecticFamilyG, symplecticFamilyH, hs] using hres

/-- Main Result, Part 2: if `s ≤ L` and `L R ≤ p s` (with `1 ≤ p ≤ q`), then
`Θ(G_p ⊔ H) = s + L R = s + L + L (R - 1)`, attaining the upper bound of Theorem 1 with `M = L`. -/
theorem symplectic_union_attains_upper_bound {m q l p : ℕ}
    (hm : 3 ≤ m) (hl : 1 ≤ l) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hLR : (l : ℝ) * (sympB m : ℝ) * sympR m ≤ (p : ℝ) * (sympA m : ℝ) ^ q) :
    let s : ℝ := (sympA m : ℝ) ^ q
    let L : ℝ := (l : ℝ) * (sympB m : ℝ)
    shannonCapacity (disjointUnionGraph (symplecticFamilyG m q p) (symplecticFamilyH m l)) =
      s + L * sympR m ∧
    shannonCapacity (disjointUnionGraph (symplecticFamilyG m q p) (symplecticFamilyH m l)) =
      s + L + L * (sympR m - 1) := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  let k := sympA m ^ (q - p)
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (sympA_pos hm1)
  have hs : (k : ℝ) * (sympA m : ℝ) ^ p = (sympA m : ℝ) ^ q := by
    dsimp [k]; rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hpq]
  let b : ℝ := sympB m
  let c : ℝ := sympC m
  have hbpos : 0 < b := by dsimp [b, sympB]; positivity
  have hcpos : 0 < c := by dsimp [c, sympC]; positivity
  have hbc : b ≤ c := Nat.cast_le.mpr (sympB_le_sympC hm2)
  have hlc : (l : ℝ) * c = (l : ℝ) * b * sympR m := by
    dsimp [sympR, b, c]
    rw [mul_assoc, mul_div_cancel₀ _ hbpos.ne']
  -- Show unionObjective m k l p is antitone on [b, c] since its derivative is ≤ 0 there
  have hant : AntitoneOn (unionObjective m k l p) (Set.Icc b c) := by
    have hdiff : ∀ x ∈ Set.Icc b c,
        HasDerivAt (unionObjective m k l p)
          (-((p : ℝ) * ((k : ℝ) * (sympA m : ℝ) ^ p * c ^ p) / x ^ (p + 1)) + (l : ℝ)) x :=
      fun x hx => hasDerivAt_unionObjective (hbpos.trans_le hx.1).ne'
    refine antitoneOn_of_deriv_nonpos (convex_Icc b c) ?_ ?_ ?_
    · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Set.Icc b c := interior_subset hx
      have hxpos : 0 < x := hbpos.trans_le hx_mem.1
      rw [(hdiff x hx_mem).deriv]
      -- Need: l ≤ p * s * c^p / x^(p+1)
      rw [hs, neg_add_nonpos_iff]
      have hpow_le : x ^ (p + 1) ≤ c ^ (p + 1) := pow_le_pow_left₀ hxpos.le hx_mem.2 (p + 1)
      have h1 : (p : ℝ) * (sympA m : ℝ) ^ q / c ≤
          (p : ℝ) * ((sympA m : ℝ) ^ q * c ^ p) / x ^ (p + 1) := by
        have hrew : (p : ℝ) * (sympA m : ℝ) ^ q / c =
            (p : ℝ) * ((sympA m : ℝ) ^ q * c ^ p) / c ^ (p + 1) := by
          rw [pow_succ]
          field_simp [hcpos.ne', pow_ne_zero p hcpos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hxpos (p + 1)) hpow_le
      have h2 : (l : ℝ) ≤ (p : ℝ) * (sympA m : ℝ) ^ q / c := by
        rw [le_div_iff₀ hcpos, hlc]
        exact hLR
      exact h2.trans h1
  obtain ⟨_, τ₀, hτ₀_mem, hτ₀_min, hcap⟩ := symplectic_union_capacity_exact hm2 hk hl hp
  have heq : unionObjective m k l p τ₀ = unionObjective m k l p c :=
    le_antisymm (hτ₀_min ⟨hbc, le_rfl⟩) (hant hτ₀_mem ⟨hbc, le_rfl⟩ hτ₀_mem.2)
  have hfc : unionObjective m k l p c = (sympA m : ℝ) ^ q + (l : ℝ) * b * sympR m := by
    dsimp [unionObjective]
    rw [hs, div_self hcpos.ne', one_pow, mul_one, hlc]
  have hmain : shannonCapacity (disjointUnionGraph (symplecticFamilyG m q p) (symplecticFamilyH m l)) =
      (sympA m : ℝ) ^ q + (l : ℝ) * b * sympR m := by
    dsimp [symplecticFamilyG, symplecticFamilyH]
    rw [hcap, heq, hfc]
  exact ⟨hmain, by rw [hmain]; ring⟩

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Main Result, Part 3: for every `K : ℝ`, there exist `m ≥ 3`, `q ≥ 1`, `l ≥ 1` such that
`G_q` and `G_1` have the same individual and product capacities with `H`, yet
`Θ(G_q ⊔ H) > K · Θ(G_1 ⊔ H)`. -/
theorem symplectic_union_ratio_unbounded (K : ℝ) :
    ∃ m q l : ℕ, 3 ≤ m ∧ 1 ≤ q ∧ 1 ≤ l ∧
      K * shannonCapacity (disjointUnionGraph (symplecticFamilyG m q 1) (symplecticFamilyH m l)) <
        shannonCapacity (disjointUnionGraph (symplecticFamilyG m q q) (symplecticFamilyH m l)) := by
  -- Step 1: pick m ≥ 4 with R = sympR m ≥ max K 0 + 2
  let M : ℕ := Nat.ceil (max K 0 + 2)
  let m : ℕ := max 4 (3 * M)
  have hm4 : 4 ≤ m := le_max_left 4 (3 * M)
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  let R : ℝ := sympR m
  have hR_ge : max K 0 + 2 ≤ R := by
    have hsq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow hm4
    have hbpos : (0 : ℝ) < sympB m := by dsimp [sympB]; positivity
    have h3m : (sympB m : ℝ) ≤ 3 * (m : ℝ) := by
      dsimp [sympB]
      have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      push_cast
      linarith
    have hMle : max K 0 + 2 ≤ (M : ℝ) := Nat.le_ceil _
    have hm_ge : 3 * (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 4 (3 * M)
    dsimp [R, sympR, sympC]
    rw [le_div_iff₀ hbpos]
    push_cast
    have hmpos : (0 : ℝ) < m := by positivity
    nlinarith
  have hR_ge2 : 2 ≤ R := by linarith [le_max_right K 0]
  have hR_gt_K1 : K + 1 < R := by linarith [le_max_left K 0]
  -- Step 2: pick q ≥ 1 large enough that q ≥ R^3 + R * b
  let b : ℝ := sympB m
  have hbpos : 0 < b := by dsimp [b, sympB]; positivity
  let q : ℕ := Nat.ceil (R ^ 3 + R * b) + 1
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hq_ge : R ^ 3 + R * b ≤ (q : ℝ) := by
    dsimp [q]
    have h1 : R ^ 3 + R * b ≤ (Nat.ceil (R ^ 3 + R * b) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  -- Step 3: pick l = ⌈R^2 * s / b⌉
  let s : ℝ := (sympA m : ℝ) ^ q
  have hs1 : 1 ≤ s := one_le_pow₀ (by exact_mod_cast sympA_pos hm1)
  have hspos : 0 < s := zero_lt_one.trans_le hs1
  let l : ℕ := Nat.ceil (R ^ 2 * s / b)
  have hl_ge : R ^ 2 * s / b ≤ (l : ℝ) := Nat.le_ceil _
  have hl1 : 1 ≤ l := by
    have hpos : 0 < R ^ 2 * s / b := by positivity
    have hlt : (0 : ℝ) < (l : ℝ) := hpos.trans_le hl_ge
    exact_mod_cast Nat.cast_pos.mp hlt
  have hl_lt : (l : ℝ) < R ^ 2 * s / b + 1 := Nat.ceil_lt_add_one (by positivity)
  let L : ℝ := (l : ℝ) * b
  have hL_ge : R ^ 2 * s ≤ L := by
    dsimp [L]; exact (div_le_iff₀ hbpos).1 hl_ge
  have hL_le : L ≤ R ^ 2 * s + b := by
    dsimp [L]
    have h1 := mul_le_mul_of_nonneg_right hl_lt.le hbpos.le
    rw [add_mul, div_mul_cancel₀ _ hbpos.ne', one_mul] at h1
    exact h1
  -- Step 4: compute Θ(G_q ⊔ H) via Part 2
  have hLR_le : L * R ≤ (q : ℝ) * s := by
    have hb_le : b ≤ b * s := le_mul_of_one_le_right hbpos.le hs1
    calc L * R ≤ (R ^ 2 * s + b) * R := mul_le_mul_of_nonneg_right hL_le (by linarith)
      _ = R ^ 3 * s + R * b := by ring
      _ ≤ R ^ 3 * s + R * (b * s) := by nlinarith
      _ = (R ^ 3 + R * b) * s := by ring
      _ ≤ (q : ℝ) * s := mul_le_mul_of_nonneg_right hq_ge hspos.le
  have hupper := (symplectic_union_attains_upper_bound hm3 hl1 hq1 le_rfl hLR_le).1
  -- Step 5: compute Θ(G_1 ⊔ H) via Part 1 with water level t = s * R
  let t : ℝ := s * R
  have ht1 : 1 ≤ t := by dsimp [t]; nlinarith
  have ht_ge_s : s ≤ t := by dsimp [t]; nlinarith
  have ht_le_L : t ≤ L := by
    dsimp [t]
    have : s * R ≤ R ^ 2 * s := by nlinarith
    linarith
  have htp : max s t * max L t = s * L * R := by
    rw [max_eq_right ht_ge_s, max_eq_left ht_le_L]
    dsimp [t]; ring
  have hlower := symplectic_union_attains_lower_bound hm3 hq1 hl1 ht1 htp
  rw [max_eq_right ht_ge_s, max_eq_left ht_le_L] at hlower
  -- Step 6: show K * (s * R + L) < s + L * R
  refine ⟨m, q, l, hm3, hq1, hl1, ?_⟩
  rw [hlower, hupper]
  have hU1_pos : 0 < s * R + L := by positivity
  -- (s + L * R) - (R - 1) * (s * R + L) = (L - R^2 * s) + s * R + s > 0
  have hgap : (R - 1) * (s * R + L) < s + L * R := by
    have : (s + L * R) - (R - 1) * (s * R + L) = (L - R ^ 2 * s) + s * R + s := by ring
    nlinarith
  have hK : K * (s * R + L) < (R - 1) * (s * R + L) :=
    mul_lt_mul_of_pos_right (by linarith) hU1_pos
  exact hK.trans hgap

/-- Concrete example from the Abstract and Table II (`m = 3, q = 2, l = 9`):
`G_1 = 7 · Σ_3ᶜ`, `G_2 = Σ_3ᶜ^{⊠ 2}`, `H = 9 · Σ_3` satisfy
`Θ(G_1) = Θ(G_2) = 49`, `Θ(H) = 63`, `Θ(G_1 ⊠ H) = Θ(G_2 ⊠ H) = 3969`,
`Θ(G_1 ⊔ H) = 126`, and `Θ(G_2 ⊔ H) = 130`. -/
theorem symplectic_example_49_63_3969 :
    let G₁ := symplecticFamilyG 3 2 1
    let G₂ := symplecticFamilyG 3 2 2
    let H := symplecticFamilyH 3 9
    shannonCapacity G₁ = 49 ∧
    shannonCapacity G₂ = 49 ∧
    shannonCapacity H = 63 ∧
    shannonCapacity (strongProd G₁ H) = 3969 ∧
    shannonCapacity (strongProd G₂ H) = 3969 ∧
    shannonCapacity (disjointUnionGraph G₁ H) = 126 ∧
    shannonCapacity (disjointUnionGraph G₂ H) = 130 := by
  have hcap1 := symplectic_family_capacities (m := 3) (q := 2) (l := 9) (p := 1)
    (by decide) (by decide) (by decide) (by decide)
  have hcap2 := symplectic_family_capacities (m := 3) (q := 2) (l := 9) (p := 2)
    (by decide) (by decide) (by decide) (by decide)
  have ha3 : (sympA 3 : ℝ) = 7 := by norm_num [sympA]
  have hb3 : (sympB 3 : ℝ) = 7 := by norm_num [sympB]
  have hc3 : (sympC 3 : ℝ) = 9 := by norm_num [sympC]
  have hR3 : sympR 3 = 9 / 7 := by dsimp [sympR]; rw [hc3, hb3]
  have hU1 : shannonCapacity (disjointUnionGraph (symplecticFamilyG 3 2 1) (symplecticFamilyH 3 9)) = 126 := by
    have h := symplectic_union_attains_lower_bound (m := 3) (q := 2) (l := 9)
      (by decide) (by decide) (by decide) (t := 63) (by norm_num) (by rw [ha3, hb3, hR3]; norm_num)
    rw [ha3, hb3] at h
    norm_num at h
    exact h
  have hU2 : shannonCapacity (disjointUnionGraph (symplecticFamilyG 3 2 2) (symplecticFamilyH 3 9)) = 130 := by
    have h := (symplectic_union_attains_upper_bound (m := 3) (q := 2) (l := 9) (p := 2)
      (by decide) (by decide) (by decide) (by decide) (by rw [ha3, hb3, hR3]; norm_num)).1
    rw [ha3, hb3, hR3] at h
    norm_num at h
    exact h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, hU1, hU2⟩
  · rw [hcap1.1, ha3]; norm_num
  · rw [hcap2.1, ha3]; norm_num
  · rw [hcap1.2.1, hb3]; norm_num
  · rw [hcap1.2.2, ha3, hb3, hR3]; norm_num
  · rw [hcap2.2.2, ha3, hb3, hR3]; norm_num

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
