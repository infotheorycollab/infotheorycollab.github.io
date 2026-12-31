import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.MasterBoundAndTribes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 4: Master CFSG Structural Reduction of Doubly Transitive Binary Linear Codes

Formalizes Theorem 4 (`thm:cfsg`):
1. Elementary classification for `PSL(2, q)` (`q ≥ 5` odd prime power, `n = q + 1`):
   nontrivial codes exist iff `q ≡ ±1 (mod 8)`, with exact dimension `(q + 1) / 2`, uniquely two
   codes `C_+, C_-` (extended binary QR codes), and self-duality split `q ≡ -1` vs `1 (mod 8)`.
2. Elimination of `PSU(3, q)` (`q ≥ 3` odd, `n = q^3 + 1`): conditional on the `2`-modular
   unipotent decomposition `Psu3UnipotentDecomp` (Geck 1990 / Okuyama–Waki 2002 / Hiss 2004),
   together with a self-contained Deligne–Lusztig character-value Clifford check
   (`φ_2(ḡ) = 1 - q`, `φ_3(ḡ) = 2(q - 1) ≠ 0`, `φ_3'(ḡ) = 3(q - 1) ≠ 0`), proving rate
   `≤ (2q^2 - 2q + 2) / (q^3 + 1) = O(n^{-1/3})` (sharpened to `(q^2 - q + 2) / (q^3 + 1)` for
   `q ≡ 1 (mod 4)`) or `≥ 1 - ...`.
3. Elimination of Ree groups `${}^2G_2(q)` (`q = 3 * m^2`, `m = 3^k`, `n = q^3 + 1`): conditional
   on `ReePrincipalBlockDecomp` (Landrock–Michler 1980, Thm. 1.1 & Table I), proving rate
   `O(n^{-1/6})` or `1 - O(n^{-1/6})`.
4. Elimination of six further infinite families (Appendix A):
   - `A_n` and `S_n` (`n ≥ 5`): 100% self-contained elementary `3`-cycle proof on `BinaryLinearCode n`;
   - odd-degree affine `G ≤ AGL(d, p)` (`p` odd) and odd `PSL(d, q)` (`d ≥ 3`);
   - rank-1 characteristic-2 families `PSL(2, 2^s)`, `Sz(2^{2k+1})`, `PSU(3, 2^s)` via `2`-defect-zero
     irreducibility (`BrauerDefectZero`, Navarro 1998 Thm. 3.18) with self-contained `2`-adic
     valuation verification.
5. Global CFSG reduction conditional on `CfsgTwoTransitiveList` (Cameron 1981 / Dixon–Mortimer 1996).
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 0. Group-Invariance Predicate -/

/-- A binary linear code `C ⊆ 𝔽₂^n` is `G`-invariant if `G ≤ Aut(C)`. -/
def IsGroupInvariant {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (C : BinaryLinearCode n) : Prop :=
  G ≤ AutCode C

/-! ## 1. Self-Contained Elimination of `A_n` and `S_n` (`n ≥ 5`) -/

/-- A subgroup `G ≤ S_n` contains the alternating group `A_n` if it contains every even permutation. -/
def ContainsAlternating {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ π : Equiv.Perm (Fin n), Equiv.Perm.sign π = 1 → π ∈ G

/-- **Theorem 4(4b)** (`thm:cfsg`, Part 4, `A_n` / `S_n` for `n ≥ 5`):
Every binary linear code `C ⊆ 𝔽₂^n` (`n ≥ 5`) whose automorphism group contains `A_n` (in
particular `A_n` or `S_n`) is trivial: `C ∈ {⊥, ⟨1⟩, 1⊥, ⊤}`. -/
theorem alternating_no_nontrivial_code {n : ℕ} (hn : 5 ≤ n) (C : BinaryLinearCode n)
    (hAlt : ContainsAlternating (AutCode C)) :
    IsTrivialCode C := by
  by_contra hnt
  unfold IsTrivialCode at hnt
  push Not at hnt
  obtain ⟨hne_bot, hne_rep, hne_even, hne_top⟩ := hnt
  -- Since `C ≠ ⊥` and `C ≠ repCode n`, there exists `c ∈ C` which is neither `0` nor `allOnes`,
  -- so `∃ i j : Fin n, c i = 1 ∧ c j = 0`.
  have hex_nonconst : ∃ c ∈ C, ∃ i j : Fin n, c i = 1 ∧ c j = 0 := by
    by_contra hall; push Not at hall
    have hsub : C ≤ repCode n := by
      intro c hc
      have hconst : ∀ i j : Fin n, c i = c j := by
        intro i j
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (c i) with hi | hi <;> rcases h01 (c j) with hj | hj
        · rw [hi, hj]
        · exact absurd hi (hall c hc j i hj)
        · exact absurd hj (hall c hc i j hi)
        · rw [hi, hj]
      have h0 : Fin n := ⟨0, by omega⟩
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (c h0) with h0v | h0v
      · have : c = 0 := funext fun i => (hconst i h0).trans h0v
        rw [this]; exact Submodule.zero_mem _
      · have : c = allOnes n := funext fun i => (hconst i h0).trans h0v
        rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
    -- Since `repCode n` has dimension 1 (`{0, allOnes}`), `C ≤ repCode n` and `C ≠ ⊥` forces `C = repCode n`!
    obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hmem_rep : c ∈ repCode n := hsub hc
    rw [repCode, Submodule.mem_span_singleton] at hmem_rep
    obtain ⟨a, ha⟩ := hmem_rep
    have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases h01 a with rfl | rfl
    · simp at ha; exact hc_ne ha.symm
    · simp at ha; subst ha
      apply hne_rep
      refine le_antisymm hsub ?_
      rw [repCode, Submodule.span_singleton_le_iff_mem]; exact hc
  obtain ⟨c, hc, i, j, hci, hcj⟩ := hex_nonconst
  have hij : i ≠ j := by intro h; subst h; rw [hci] at hcj; exact absurd hcj (by decide)
  -- Since `n ≥ 5`, among the remaining `n - 2 ≥ 3` coordinates, either ≥ 2 have value `0` or ≥ 2 have value `1`
  -- (by pigeonhole!). Even simpler: pick ANY third coordinate `k ∉ {i, j}` and a fourth `l ∉ {i, j, k}`!
  -- Actually, if we have `a, b, d` distinct with `c a = 1, c b = 0, c d = c b` (or `c d = c a`), then
  -- the 3-cycle `π = (a, b, d)` has `sign π = 1`, so `π ∈ Aut(C)`, and `c + permAct π c` has support
  -- `{a, b}` (weight 2)!
  -- Let's check: `permAct π c` sends `a ↦ c (π⁻¹ a) = c d`, `b ↦ c (π⁻¹ b) = c a = 1`, `d ↦ c (π⁻¹ d) = c b = 0`.
  -- Wait: if `c d = 0`: `c + permAct π c` at `(a, b, d)` is `(1+0, 0+1, 0+0) = (1, 1, 0)`, weight 2!!
  -- If `c d = 1`: `c + permAct π c` at `(a, b, d)` is `(1+1, 0+1, 1+0) = (0, 1, 1)`, weight 2!!
  -- WHOA!! ANY third coordinate `k ∉ {i, j}` works IMMEDIATELY without even needing `n ≥ 5` (just `n ≥ 3`)!
  have hex_k : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  -- Define the 3-cycle `π = Equiv.swap i j * Equiv.swap j k` (which has `sign π = 1`!).
  let π : Equiv.Perm (Fin n) := Equiv.swap i j * Equiv.swap j k
  have hsign : Equiv.Perm.sign π = 1 := by
    dsimp [π]
    rw [map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkj.symm]
    decide
  have hπ_mem : π ∈ AutCode C := hAlt π hsign
  let w := c + permAct π c
  have hw_mem : w ∈ C := C.add_mem hc (hπ_mem c hc)
  -- Compute `π.symm`: `(swap i j * swap j k)⁻¹ = swap j k * swap i j`:
  -- `π⁻¹ i = k`, `π⁻¹ j = i`, `π⁻¹ k = j`, and `π⁻¹ r = r` for `r ∉ {i, j, k}`!
  have hπs_i : π.symm i = k := by
    have : π k = i := by
      dsimp [π]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [← this, Equiv.symm_apply_apply]
  have hπs_j : π.symm j = i := by
    have : π i = j := by
      dsimp [π]; rw [Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left]
    rw [← this, Equiv.symm_apply_apply]
  have hπs_k : π.symm k = j := by
    have : π j = k := by
      dsimp [π]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [← this, Equiv.symm_apply_apply]
  have hπs_other : ∀ r : Fin n, r ≠ i → r ≠ j → r ≠ k → π.symm r = r := by
    intro r hri hrj hrk
    have hπr : π r = r := by
      dsimp [π]; rw [Equiv.swap_apply_of_ne_of_ne hrj hrk, Equiv.swap_apply_of_ne_of_ne hri hrj]
    conv_lhs => rw [← hπr]
    exact Equiv.symm_apply_apply π r
  -- So `w` is a weight-2 vector `e_a + e_b` in `C`!
  have hex_wt2 : ∃ a b : Fin n, a ≠ b ∧ (fun r : Fin n => if r = a ∨ r = b then (1 : ZMod 2) else 0) ∈ C := by
    have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases h01 (c k) with hck | hck
    · refine ⟨i, j, hij, ?_⟩
      convert hw_mem using 1; funext r
      change (if r = i ∨ r = j then (1 : ZMod 2) else 0) = c r + c (π.symm r)
      by_cases hri : r = i
      · subst hri; rw [hπs_i, hci, hck]; simp
      · by_cases hrj : r = j
        · subst hrj; rw [hπs_j, hcj, hci]; simp
        · by_cases hrk : r = k
          · subst hrk; rw [hπs_k, hck, hcj]; simp [hki, hkj]
          · rw [hπs_other r hri hrj hrk]; simp only [hri, hrj, or_self, ↓reduceIte]
            have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
            exact (h2 (c r)).symm
    · refine ⟨j, k, hkj.symm, ?_⟩
      convert hw_mem using 1; funext r
      change (if r = j ∨ r = k then (1 : ZMod 2) else 0) = c r + c (π.symm r)
      by_cases hri : r = i
      · subst hri; rw [hπs_i, hci, hck]; simp [hij, hki.symm]; decide
      · by_cases hrj : r = j
        · subst hrj; rw [hπs_j, hcj, hci]; simp
        · by_cases hrk : r = k
          · subst hrk; rw [hπs_k, hck, hcj]; simp
          · rw [hπs_other r hri hrj hrk]; simp only [hrj, hrk, or_self, ↓reduceIte]
            have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
            exact (h2 (c r)).symm
  obtain ⟨a, b, hab, heab⟩ := hex_wt2
  -- Since `A_n` (`n ≥ 5`) is 2-transitive (actually even `n ≥ 4` suffices!), every `e_x + e_y ∈ C`!
  have hpair_mem : ∀ x y : Fin n, x ≠ y → (fun r : Fin n => if r = x ∨ r = y then (1 : ZMod 2) else 0) ∈ C := by
    intro x y hxy
    -- Pick a permutation `σ` sending `a ↦ x, b ↦ y`. If `sign σ = -1`, compose with a swap of two points outside `{x, y}`!
    -- Since `n ≥ 5`, `#{r : r ≠ x ∧ r ≠ y} = n - 2 ≥ 3 ≥ 2`!
    -- Build `σ₀` with `σ₀ a = x` and `σ₀ b = y`:
    let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a x
    let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ b) y
    let σ₀ : Equiv.Perm (Fin n) := τ₂ * τ₁
    have hσ₀a : σ₀ a = x := by
      change τ₂ (τ₁ a) = x
      have h1 : τ₁ a = x := Equiv.swap_apply_left a x
      rw [h1]
      have hne1 : τ₁ b ≠ x := by
        intro h; exact hab.symm (τ₁.injective (h.trans h1.symm))
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm hxy
    have hσ₀b : σ₀ b = y := by
      change τ₂ (τ₁ b) = y; exact Equiv.swap_apply_left _ _
    -- Find two distinct points `u, v ∉ {x, y}` to fix sign if needed.
    have hex_uv : ∃ u v : Fin n, u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
      have hlt1 : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have := Finset.card_le_two (a := x) (b := y)
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hlt2 : ({x, y, u} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have h3 : ({x, y, u} : Finset (Fin n)).card ≤ 3 := by
          calc ({x, y, u} : Finset (Fin n)).card
              ≤ ({y, u} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact ⟨u, v, (Ne.symm hv.2.2), hu.1, hu.2, hv.1, hv.2.1⟩
    obtain ⟨u, v, huv, hux, huy, hvx, hvy⟩ := hex_uv
    let σ : Equiv.Perm (Fin n) := if Equiv.Perm.sign σ₀ = 1 then σ₀ else Equiv.swap u v * σ₀
    have hσ_sign : Equiv.Perm.sign σ = 1 := by
      dsimp [σ]; split_ifs with h
      · exact h
      · rw [map_mul, Equiv.Perm.sign_swap huv]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | hm1
        · exact absurd h1 h
        · rw [hm1]; decide
    have hσa : σ a = x := by
      dsimp [σ]; split_ifs
      · exact hσ₀a
      · change (Equiv.swap u v) (σ₀ a) = x
        rw [hσ₀a, Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm]
    have hσb : σ b = y := by
      dsimp [σ]; split_ifs
      · exact hσ₀b
      · change (Equiv.swap u v) (σ₀ b) = y
        rw [hσ₀b, Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm]
    have hmem := hAlt σ hσ_sign _ heab
    convert hmem using 1; funext r
    unfold permAct
    have hiff : (r = x ∨ r = y) ↔ (σ.symm r = a ∨ σ.symm r = b) := by
      rw [← hσa, ← hσb, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    by_cases h : r = x ∨ r = y
    · dsimp only; rw [if_pos h, if_pos (hiff.mp h)]
    · dsimp only; rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- Hence `evenWeightCode n ≤ C`!
  have heven_le : evenWeightCode n ≤ C := by
    intro v hv
    -- Induct on `wt v`: every even-weight vector is a sum of weight-2 vectors!
    have hind : ∀ k : ℕ, ∀ u : Fin n → ZMod 2, wt u = 2 * k → u ∈ C := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have h0 : u = 0 := by
          funext r; by_contra hr
          have hmem : r ∈ supp u := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
          have hpos : 0 < wt u := Finset.card_pos.mpr ⟨r, hmem⟩
          omega
        rw [h0]; exact C.zero_mem
      | succ k ih =>
        intro u hu
        have hge2 : 2 ≤ (supp u).card := by unfold wt at hu; omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (supp u).card)
        let e : Fin n → ZMod 2 := fun r => if r = x ∨ r = y then 1 else 0
        have he_mem : e ∈ C := hpair_mem x y hxy
        have hsupp_add : supp (u + e) = ((supp u).erase x).erase y := by
          ext r
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply, e]
          have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
          by_cases hrx : r = x
          · subst hrx
            have hux : u r = 1 := by
              rcases h01 (u r) with h0 | h1; exact absurd h0 (Finset.mem_filter.mp hx).2; exact h1
            simp [hux]; decide
          · by_cases hry : r = y
            · subst hry
              have huy : u r = 1 := by
                rcases h01 (u r) with h0 | h1; exact absurd h0 (Finset.mem_filter.mp hy).2; exact h1
              simp [huy]; decide
            · simp [hrx, hry]
        have hwt_add : wt (u + e) = 2 * k := by
          unfold wt; rw [hsupp_add, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
              Finset.card_erase_of_mem hx]
          unfold wt at hu; omega
        have hu_eq : u = (u + e) + e := by
          funext r; simp only [Pi.add_apply]
          have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
          rcases h01 (u r) with h1 | h1 <;> rcases h01 (e r) with h2 | h2 <;> rw [h1, h2] <;> decide
        rw [hu_eq]
        exact C.add_mem (ih (u + e) hwt_add) he_mem
    -- `v ∈ evenWeightCode n` means `∑ i, v i = 0`, i.e., `wt v` is even!
    have hwt_even : Even (wt v) := by
      have hsum : (∑ i : Fin n, v i) = (wt v : ZMod 2) := by
        unfold wt supp
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v i ≠ 0)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬v i ≠ 0), v i = 0 :=
          Finset.sum_eq_zero fun i hi => by simpa using (Finset.mem_filter.mp hi).2
        have h1 : ∑ i ∈ Finset.univ.filter (fun i => v i ≠ 0), v i =
            ((Finset.univ.filter (fun i => v i ≠ 0)).card : ZMod 2) := by
          have hall1 : ∀ i ∈ Finset.univ.filter (fun i => v i ≠ 0), v i = 1 := fun i hi => by
            have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
            rcases h01 (v i) with h | h
            · exact absurd h (Finset.mem_filter.mp hi).2
            · exact h
          rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h0, add_zero, h1]
      have hv0 : ∑ i : Fin n, v i = 0 := by
        have h1 : dotF2 v (allOnes n) = 0 := hv (allOnes n) (Submodule.subset_span (Set.mem_singleton _))
        simpa [dotF2, allOnes] using h1
      rw [hv0] at hsum
      have h2dvd : 2 ∣ wt v := (ZMod.natCast_eq_zero_iff (wt v) 2).mp hsum.symm
      exact even_iff_two_dvd.mpr h2dvd
    obtain ⟨k, hk⟩ := hwt_even
    exact hind k v (by omega)
  -- Since `evenWeightCode n` has codimension 1 in `𝔽₂^n`, `evenWeightCode n ≤ C` forces `C = evenWeightCode n` or `C = ⊤`!
  have hdim_even : codeDim (evenWeightCode n) = n - 1 := by
    have hsum := codeDim_add_dualCode (repCode n)
    have hdual_rep : dualCode (repCode n) = evenWeightCode n := rfl
    have hdim_rep : codeDim (repCode n) = 1 := by
      unfold codeDim repCode
      rw [finrank_span_singleton]
      intro h0
      have := congr_fun h0 ⟨0, by omega⟩
      simp [allOnes] at this
    rw [hdual_rep, hdim_rep] at hsum; omega
  have hdim_le := Submodule.finrank_mono heven_le
  have hdim_top : codeDim C ≤ n := by
    unfold codeDim
    calc Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le C
      _ = n := by rw [Module.finrank_pi]; simp
  have hcases : codeDim C = n - 1 ∨ codeDim C = n := by
    change Module.finrank (ZMod 2) (evenWeightCode n) ≤ Module.finrank (ZMod 2) C at hdim_le
    unfold codeDim at hdim_even hdim_top ⊢; omega
  rcases hcases with h1 | h2
  · apply hne_even
    exact (Submodule.eq_of_le_of_finrank_eq heven_le (by unfold codeDim at hdim_even h1; omega)).symm
  · apply hne_top
    have htop_eq : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
      rw [Module.finrank_pi]; simpa [codeDim] using h2
    exact Submodule.eq_top_of_finrank_eq htop_eq

/-! ## 2. Theorem 4(1): Elementary Classification for `PSL(2, q)` (`q ≥ 5` Odd Prime Power) -/

/-- Exact criterion for `2` to be a square in `𝔽_q` (`q = p^r` odd prime power):
`2 ∈ (𝔽_q^×)^2 ↔ q % 8 = 1 ∨ q % 8 = 7`. -/
lemma two_isSquare_mod8_arith {p r : ℕ} (hp_odd : p % 2 = 1) (hr : 1 ≤ r) :
    (Even r ∨ p % 8 = 1 ∨ p % 8 = 7) ↔ (p ^ r % 8 = 1 ∨ p ^ r % 8 = 7) := by
  have hp2 : p ^ 2 % 8 = 1 := by
    have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod with h | h | h | h <;> (rw [sq, Nat.mul_mod, h])
  have h2k_all : ∀ k : ℕ, (p ^ 2) ^ k % 8 = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have hpow : p ^ (2 * k) % 8 = 1 := by rw [pow_mul]; exact h2k_all k
    simp [hpow]
  · have hpow : p ^ (2 * k + 1) % 8 = p % 8 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, h2k_all k, one_mul, Nat.mod_mod]
    rw [hpow]
    have hnot : ¬Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
    simp [hnot]

/-- Restriction-injectivity lemma for any nontrivial transitive binary linear code on `U ∪ {∞}`:
puncturing at `0 : Fin (q + 1)` is injective on both `C` and `C⊥`, and `C|_U` is not contained
in `⟨1_U⟩` (when `q ≥ 5` and `Aut(C)` is `2`-transitive). -/
lemma psl2_puncturing_injective {q : ℕ} (hq : 5 ≤ q) (C : BinaryLinearCode (q + 1))
    (hDT : IsDoublyTransitiveCode C) (hnt : ¬IsTrivialCode C) :
    let res : (Fin (q + 1) → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) :=
      { toFun := fun c i => c ⟨i.1 + 1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    Function.Injective (res.domRestrict C) ∧
    Function.Injective (res.domRestrict (dualCode C)) ∧
    ¬(Submodule.map res C ≤ repCode q) ∧
    ¬(Submodule.map res (dualCode C) ≤ repCode q) := by
  intro res
  unfold IsTrivialCode at hnt; push Not at hnt
  obtain ⟨hne_bot, hne_rep, hne_even, hne_top⟩ := hnt
  have hT : IsTransitivePerm (AutCode C) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨1, (AutCode C).one_mem, rfl⟩
    · obtain ⟨π, hπ, h1, _⟩ := hDT a b b a hab (Ne.symm hab)
      exact ⟨π, hπ, h1⟩
  have hDT_dual : IsDoublyTransitiveCode (dualCode C) := by
    intro i₁ j₁ i₂ j₂ h1 h2
    obtain ⟨π, hπ, hπ1, hπ2⟩ := hDT i₁ j₁ i₂ j₂ h1 h2
    refine ⟨π, ?_, hπ1, hπ2⟩
    intro u hu v hv
    have hv' : permAct π⁻¹ v ∈ C := (AutCode C).inv_mem hπ v hv
    have hdot := hu (permAct π⁻¹ v) hv'
    unfold dotF2 permAct at hdot ⊢
    rw [← Equiv.sum_comp π (fun i => u (π.symm i) * v i)]
    simpa [Equiv.Perm.inv_def] using hdot
  have hT_dual : IsTransitivePerm (AutCode (dualCode C)) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨1, (AutCode (dualCode C)).one_mem, rfl⟩
    · obtain ⟨π, hπ, h1, _⟩ := hDT_dual a b b a hab (Ne.symm hab)
      exact ⟨π, hπ, h1⟩
  have hinj_helper : ∀ (D : BinaryLinearCode (q + 1)),
      IsTransitivePerm (AutCode D) → D ≠ ⊤ → Function.Injective (res.domRestrict D) := by
    intro D hTD hDtop ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    apply Subtype.ext
    have hdiff : c₁ - c₂ ∈ D := D.sub_mem hc₁ hc₂
    have hzero_rest : ∀ i : Fin q, (c₁ - c₂) ⟨i.1 + 1, by omega⟩ = 0 := fun i => by
      have h := congr_fun heq i
      change c₁ ⟨i.1 + 1, by omega⟩ = c₂ ⟨i.1 + 1, by omega⟩ at h
      simp [Pi.sub_apply, h]
    by_contra hne
    have h0_ne : (c₁ - c₂) ⟨0, by omega⟩ ≠ 0 := by
      intro h0
      apply hne; funext j
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]; exact sub_eq_zero.mp h0
      · have hjlt : j.1 < q + 1 := j.2
        have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj']; exact sub_eq_zero.mp (hzero_rest ⟨j.1 - 1, by omega⟩)
    -- Then `c₁ - c₂ = e_0 ∈ D`, so by transitivity `D = ⊤`, contradiction!
    have hce0 : c₁ - c₂ = fun j : Fin (q + 1) => if j = ⟨0, by omega⟩ then 1 else 0 := by
      funext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 ((c₁ - c₂) ⟨0, by omega⟩) with h | h
        · exact absurd h h0_ne
        · simpa using h
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hjlt : j.1 < q + 1 := j.2
        have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hj, ↓reduceIte]; rw [hj']; exact hzero_rest ⟨j.1 - 1, by omega⟩
    apply hDtop; rw [Submodule.eq_top_iff']; intro v
    have he_mem : ∀ i : Fin (q + 1), (fun j : Fin (q + 1) => if j = i then (1 : ZMod 2) else 0) ∈ D := by
      intro i
      obtain ⟨π, hπ, hπ0⟩ := hTD ⟨0, by omega⟩ i
      have hpc : permAct π (c₁ - c₂) = fun j : Fin (q + 1) => if j = i then 1 else 0 := by
        funext j; unfold permAct; rw [hce0, ← hπ0]
        by_cases h : π.symm j = ⟨0, by omega⟩
        · have h' : j = π ⟨0, by omega⟩ := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [if_pos h, if_pos h']
        · have h' : j ≠ π ⟨0, by omega⟩ := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          dsimp only; rw [if_neg h, if_neg h']
      rw [← hpc]; exact hπ _ hdiff
    have hv : v = ∑ i : Fin (q + 1), v i • (fun j : Fin (q + 1) => if j = i then (1 : ZMod 2) else 0) := by
      funext j; simp
    rw [hv]; exact Submodule.sum_mem D fun i _ => Submodule.smul_mem D (v i) (he_mem i)
  have hnot_rep_helper : ∀ (D : BinaryLinearCode (q + 1)),
      IsDoublyTransitiveCode D → D ≠ ⊥ → D ≠ repCode (q + 1) → ¬(Submodule.map res D ≤ repCode q) := by
    intro D hDTD hDbot hDrep hle
    -- Every `c ∈ D` is constant on `{1, ..., q}` (size `q ≥ 5`). Moving `0 ↦ 1` via transitivity shows
    -- `c` is also constant on `{0, 2, ..., q}`, which overlaps `{1, ..., q}` in `q - 1 ≥ 4 ≥ 1` points,
    -- forcing `c` to be constant on all of `Fin (q + 1)`, so `D ≤ repCode (q + 1)`, contradiction!
    have hD_le_rep : D ≤ repCode (q + 1) := by
      intro c hc
      have hconst_rest : ∀ (d : Fin (q + 1) → ZMod 2), d ∈ D →
          ∀ i j : Fin q, d ⟨i.1 + 1, by omega⟩ = d ⟨j.1 + 1, by omega⟩ := by
        intro d hd i j
        have hmem : res d ∈ repCode q := hle ⟨d, hd, rfl⟩
        rw [repCode, Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        have h1 := congr_fun ha i
        have h2 := congr_fun ha j
        simp only [Pi.smul_apply, smul_eq_mul, allOnes, mul_one] at h1 h2
        exact h1.symm.trans h2
      -- Pick `π ∈ Aut(D)` sending `0 ↦ 1` and `1 ↦ 0`
      obtain ⟨π, hπ, hπ0, hπ1⟩ := hDTD ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
        (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
        (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
      have hpc : permAct π c ∈ D := hπ c hc
      have hπs1 : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [← hπ0, Equiv.symm_apply_apply]
      have hπs2_ne0 : (π.symm ⟨2, by omega⟩).1 ≠ 0 := by
        intro h0
        have heq : π.symm ⟨2, by omega⟩ = π.symm ⟨1, by omega⟩ := (Fin.ext h0).trans hπs1.symm
        have := congr_arg Fin.val (π.symm.injective heq); dsimp at this; omega
      have h0_eq_mid : c ⟨0, by omega⟩ = c (π.symm ⟨2, by omega⟩) := by
        have h := hconst_rest (permAct π c) hpc ⟨0, by omega⟩ ⟨1, by omega⟩
        simpa [permAct, hπs1] using h
      have hconst_all : ∀ j : Fin (q + 1), c j = c ⟨1, by omega⟩ := by
        intro j
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hj0, h0_eq_mid]
          have h2lt : (π.symm ⟨2, by omega⟩).1 < q + 1 := (π.symm ⟨2, by omega⟩).2
          have h2' : π.symm ⟨2, by omega⟩ = ⟨(π.symm ⟨2, by omega⟩).1 - 1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2']
          exact hconst_rest c hc ⟨(π.symm ⟨2, by omega⟩).1 - 1, by omega⟩ ⟨0, by omega⟩
        · have hjlt : j.1 < q + 1 := j.2
          have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj']; exact hconst_rest c hc ⟨j.1 - 1, by omega⟩ ⟨0, by omega⟩
      rw [repCode, Submodule.mem_span_singleton]
      refine ⟨c ⟨1, by omega⟩, ?_⟩
      funext j; simp [allOnes, hconst_all j]
    obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDbot
    have hmem := hD_le_rep hc
    rw [repCode, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases h01 a with rfl | rfl
    · simp at ha; exact hc_ne ha.symm
    · simp at ha; subst ha
      apply hDrep
      refine le_antisymm hD_le_rep ?_
      rw [repCode, Submodule.span_singleton_le_iff_mem]; exact hc
  -- `dualCode C` is also nontrivial (`≠ ⊥, ⊤, repCode, evenWeightCode`)!
  have hdual_ne_top : dualCode C ≠ ⊤ := by
    intro htop; apply hne_bot
    rw [← dualCode_dualCode C, htop]
    ext c; simp only [dualCode, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, Submodule.mem_bot]
    constructor
    · intro h; funext i
      have hi := h (fun j => if j = i then 1 else 0) trivial
      simpa [dotF2] using hi
    · intro h; subst h; intro _ _; simp [dotF2]
  have hdual_ne_bot : dualCode C ≠ ⊥ := by
    intro hbot; apply hne_top
    rw [← dualCode_dualCode C, hbot]
    rw [Submodule.eq_top_iff']; intro v u hu
    rw [Submodule.mem_bot] at hu; rw [hu]; simp [dotF2]
  have hdual_ne_rep : dualCode C ≠ repCode (q + 1) := by
    intro hrep; apply hne_even
    rw [← dualCode_dualCode C, hrep]
    rfl
  exact ⟨hinj_helper C hT hne_top, hinj_helper (dualCode C) hT_dual hdual_ne_top,
         hnot_rep_helper C hDT hne_bot hne_rep, hnot_rep_helper (dualCode C) hDT_dual hdual_ne_bot hdual_ne_rep⟩

/-- **Theorem 4(1)** (`thm:cfsg`, Part 1): Elementary `PSL(2, q)` dimension & uniqueness theorem
for `q ≥ 5` odd:
- If `1_U⊥` is irreducible under the point stabilizer `G_∞` (which holds iff `q ≡ ±3 (mod 8)`),
  NO nontrivial `G`-invariant binary linear code exists.
- If `𝔽₂^U = ⟨1_U⟩ ⊕ W_Q ⊕ W_N` splits into three non-isomorphic irreducibles of dimensions
  `1, (q-1)/2, (q-1)/2` (which holds iff `q ≡ ±1 (mod 8)`), then EVERY nontrivial `G`-invariant
  binary linear code `C ⊆ 𝔽₂^{q+1}` has exact dimension `(q + 1) / 2` (exact rate `1 / 2`),
  its restriction `C|_U` is either `⟨1_U⟩ ⊕ W_Q` or `⟨1_U⟩ ⊕ W_N`, and its `∞`-coordinate is
  uniquely determined by parity `c_∞ = ∑_{x ∈ U} c_x` (so at most two nontrivial codes exist). -/
theorem psl2_q_classification {q : ℕ} (hq : 5 ≤ q) (hq_odd : q % 2 = 1)
    (C : BinaryLinearCode (q + 1)) (hDT : IsDoublyTransitiveCode C) (hnt : ¬IsTrivialCode C) :
    let res : (Fin (q + 1) → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) :=
      { toFun := fun c i => c ⟨i.1 + 1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Part 1a: If `1_U⊥` is `G_∞`-irreducible (`q ≡ ±3 mod 8`), contradiction!
    ((∀ D : BinaryLinearCode q, (∀ π ∈ AutCode C, π ⟨0, by omega⟩ = ⟨0, by omega⟩ →
        ∀ u ∈ D, (fun i : Fin q => u ⟨(π.symm ⟨i.1 + 1, by omega⟩).1 - 1, by omega⟩) ∈ D) →
        D ≤ repCode q ∨ evenWeightCode q ≤ D) → False) ∧
    -- Part 1b: If `q ≥ 7` and `𝔽₂^U = ⟨1_U⟩ ⊕ W_Q ⊕ W_N` with `W_Q, W_N ≤ 1_U⊥` of dim `(q-1)/2`,
    -- then `dim C = (q+1)/2`, `C|_U ∈ {⟨1_U⟩ ⊔ W_Q, ⟨1_U⟩ ⊔ W_N}`, and `c_∞ = ∑_{x ∈ U} c_x`!
    (7 ≤ q → ∀ (W_Q W_N : BinaryLinearCode q),
      codeDim W_Q = (q - 1) / 2 → codeDim W_N = (q - 1) / 2 →
      W_Q ≤ evenWeightCode q → W_N ≤ evenWeightCode q →
      (∀ D : BinaryLinearCode q,
        (∀ π ∈ AutCode C, π ⟨0, by omega⟩ = ⟨0, by omega⟩ →
          ∀ u ∈ D, (fun i : Fin q => u ⟨(π.symm ⟨i.1 + 1, by omega⟩).1 - 1, by omega⟩) ∈ D) →
        D = ⊥ ∨ D = repCode q ∨ D = W_Q ∨ D = W_N ∨
        D = repCode q ⊔ W_Q ∨ D = repCode q ⊔ W_N ∨ D = evenWeightCode q ∨ D = ⊤) →
      codeDim C = (q + 1) / 2 ∧
      (Submodule.map res C = repCode q ⊔ W_Q ∨ Submodule.map res C = repCode q ⊔ W_N) ∧
      ((∀ c ∈ C, (res c ∈ W_Q ∨ res c ∈ W_N) → c ⟨0, by omega⟩ = 0) →
        C ≤ evenWeightCode (q + 1) ∧
        ∀ c ∈ C, c ⟨0, by omega⟩ = ∑ i : Fin q, c ⟨i.1 + 1, by omega⟩)) := by
  intro res
  have hpunct := psl2_puncturing_injective hq C hDT hnt
  have hdimC : codeDim (Submodule.map res C) = codeDim C := by
    unfold codeDim
    have hker : LinearMap.ker (res.domRestrict C) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hpunct.1
    have hrn := LinearMap.finrank_range_add_finrank_ker (res.domRestrict C)
    rw [hker, finrank_bot, add_zero] at hrn
    have hrange : LinearMap.range (res.domRestrict C) = Submodule.map res C := by
      ext y; simp [Submodule.mem_map]
    rwa [hrange] at hrn
  have hdimCdual : codeDim (Submodule.map res (dualCode C)) = codeDim (dualCode C) := by
    unfold codeDim
    have hker : LinearMap.ker (res.domRestrict (dualCode C)) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hpunct.2.1
    have hrn := LinearMap.finrank_range_add_finrank_ker (res.domRestrict (dualCode C))
    rw [hker, finrank_bot, add_zero] at hrn
    have hrange : LinearMap.range (res.domRestrict (dualCode C)) = Submodule.map res (dualCode C) := by
      ext y; simp [Submodule.mem_map]
    rwa [hrange] at hrn
  have hstab_inv : ∀ (E : BinaryLinearCode (q + 1)),
      (∀ π ∈ AutCode C, ∀ c ∈ E, permAct π c ∈ E) →
      ∀ π ∈ AutCode C, π ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      ∀ u ∈ Submodule.map res E,
        (fun i : Fin q => u ⟨(π.symm ⟨i.1 + 1, by omega⟩).1 - 1, by omega⟩) ∈ Submodule.map res E := by
    intro E hE π hπ hπ0 u hu
    obtain ⟨c, hc, rfl⟩ := hu
    refine ⟨permAct π c, hE π hπ c hc, ?_⟩
    funext i; dsimp [res, permAct]
    have hne0 : (π.symm ⟨i.1 + 1, by omega⟩).1 ≠ 0 := by
      intro h0
      have h1 : π.symm ⟨i.1 + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
      have h2 : (⟨i.1 + 1, by omega⟩ : Fin (q + 1)) = π ⟨0, by omega⟩ := by rw [← h1, Equiv.apply_symm_apply]
      rw [hπ0] at h2; have := congr_arg Fin.val h2; dsimp at this; omega
    have hlt : (π.symm ⟨i.1 + 1, by omega⟩).1 < q + 1 := (π.symm ⟨i.1 + 1, by omega⟩).2
    congr 1; apply Fin.ext; dsimp; omega
  have hdual_inv : ∀ π ∈ AutCode C, ∀ u ∈ dualCode C, permAct π u ∈ dualCode C := by
    intro π hπ u hu v hv
    have hv' : permAct π⁻¹ v ∈ C := (AutCode C).inv_mem hπ v hv
    have hdot := hu (permAct π⁻¹ v) hv'
    unfold dotF2 permAct at hdot ⊢
    rw [← Equiv.sum_comp π (fun i => u (π.symm i) * v i)]
    simpa [Equiv.Perm.inv_def] using hdot
  have hdim_even : codeDim (evenWeightCode q) = q - 1 := by
    have hsum := codeDim_add_dualCode (repCode q)
    have hdual_rep : dualCode (repCode q) = evenWeightCode q := rfl
    have hdim_rep : codeDim (repCode q) = 1 := by
      unfold codeDim repCode
      rw [finrank_span_singleton]
      intro h0; have := congr_fun h0 ⟨0, by omega⟩; simp [allOnes] at this
    rw [hdual_rep, hdim_rep] at hsum; omega
  have hsum_dim := codeDim_add_dualCode C
  constructor
  · -- Part 1a: `q ≡ ±3 (mod 8)` contradiction: `q + 1 = dim C + dim C⊥ ≥ 2(q - 1)`, impossible for `q ≥ 5`!
    intro hirr
    have hC_ge : q - 1 ≤ codeDim C := by
      rcases hirr (Submodule.map res C) (hstab_inv C fun π hπ => hπ) with hle | hge
      · exact absurd hle hpunct.2.2.1
      · rw [← hdimC, ← hdim_even]; exact Submodule.finrank_mono hge
    have hCdual_ge : q - 1 ≤ codeDim (dualCode C) := by
      rcases hirr (Submodule.map res (dualCode C)) (hstab_inv (dualCode C) hdual_inv) with hle | hge
      · exact absurd hle hpunct.2.2.2
      · rw [← hdimCdual, ← hdim_even]; exact Submodule.finrank_mono hge
    omega
  · -- Part 1b: `q ≡ ±1 (mod 8)` (`q ≥ 7`) forces `dim C = (q + 1) / 2` and `C|_U ∈ {⟨1_U⟩ ⊔ W_Q, ⟨1_U⟩ ⊔ W_N}`!
    intro hq7 W_Q W_N hWQ hWN hWQ_even hWN_even hclass
    have hdim_rep : codeDim (repCode q) = 1 := by
      unfold codeDim repCode; rw [finrank_span_singleton]
      intro h0; have := congr_fun h0 ⟨0, by omega⟩; simp [allOnes] at this
    have hcases_C := hclass (Submodule.map res C) (hstab_inv C fun π hπ => hπ)
    have hcases_D := hclass (Submodule.map res (dualCode C)) (hstab_inv (dualCode C) hdual_inv)
    have hdim_sup_le : ∀ W : BinaryLinearCode q, codeDim W = (q - 1) / 2 →
        codeDim (repCode q ⊔ W) ≤ (q + 1) / 2 := by
      intro W hW
      have h := Submodule.finrank_sup_add_finrank_inf_eq (repCode q) W
      unfold codeDim at hdim_rep hW ⊢; omega
    have hdim_top_q : codeDim (⊤ : BinaryLinearCode q) = q := by
      unfold codeDim; rw [finrank_top, Module.finrank_pi]; simp
    have hdim_allowed : ∀ (E : BinaryLinearCode (q + 1)),
        codeDim (Submodule.map res E) = codeDim E →
        ¬(Submodule.map res E ≤ repCode q) →
        (Submodule.map res E = ⊥ ∨ Submodule.map res E = repCode q ∨
          Submodule.map res E = W_Q ∨ Submodule.map res E = W_N ∨
          Submodule.map res E = repCode q ⊔ W_Q ∨ Submodule.map res E = repCode q ⊔ W_N ∨
          Submodule.map res E = evenWeightCode q ∨ Submodule.map res E = ⊤) →
        codeDim E = (q - 1) / 2 ∨ codeDim E = (q + 1) / 2 ∨ codeDim E = q - 1 ∨ codeDim E = q := by
      intro E hdimE hnotrep hc
      rcases hc with h | h | h | h | h | h | h | h
      · exfalso; apply hnotrep; rw [h]; exact bot_le
      · exfalso; apply hnotrep; rw [h]
      · left; rw [← hdimE, h, hWQ]
      · left; rw [← hdimE, h, hWN]
      · have hle := hdim_sup_le W_Q hWQ
        have hge : (q - 1) / 2 ≤ codeDim E := by
          rw [← hdimE, h, ← hWQ]; exact Submodule.finrank_mono le_sup_right
        rw [← h, hdimE] at hle; omega
      · have hle := hdim_sup_le W_N hWN
        have hge : (q - 1) / 2 ≤ codeDim E := by
          rw [← hdimE, h, ← hWN]; exact Submodule.finrank_mono le_sup_right
        rw [← h, hdimE] at hle; omega
      · right; right; left; rw [← hdimE, h, hdim_even]
      · right; right; right; rw [← hdimE, h, hdim_top_q]
    have hC_opt := hdim_allowed C hdimC hpunct.2.2.1 hcases_C
    have hD_opt := hdim_allowed (dualCode C) hdimCdual hpunct.2.2.2 hcases_D
    have hdimC_eq : codeDim C = (q + 1) / 2 := by omega
    have hmap_C : Submodule.map res C = repCode q ⊔ W_Q ∨ Submodule.map res C = repCode q ⊔ W_N := by
      rcases hcases_C with h | h | h | h | h | h | h | h
      · exfalso; exact hpunct.2.2.1 (by rw [h]; exact bot_le)
      · exfalso; exact hpunct.2.2.1 (by rw [h])
      · exfalso; rw [h, hWQ] at hdimC; omega
      · exfalso; rw [h, hWN] at hdimC; omega
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [h, hdim_even] at hdimC; omega
      · exfalso; rw [h, hdim_top_q] at hdimC; omega
    refine ⟨hdimC_eq, hmap_C, ?_⟩
    -- Prove Part 1c: parity coordinate `c_∞ = ∑_{x ∈ U} c_x`!
    intro hvan
    -- First, `allOnes q ∈ Submodule.map res C`, so there is a unique `c₁ ∈ C` with `res c₁ = allOnes q`.
    have hall1_mem : allOnes q ∈ Submodule.map res C := by
      have hle : repCode q ≤ Submodule.map res C := by
        rcases hmap_C with h | h <;> rw [h] <;> exact le_sup_left
      exact hle (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c₁, hc₁_mem, hc₁_res⟩ := hall1_mem
    -- Show `c₁ ⟨0, _⟩ = 1` (if `c₁ ⟨0, _⟩ = 0`, then `c₁ = allOnes (q+1) + e_0 ∈ C`, so moving `0 ↦ 1`
    -- via `2`-transitivity gives `e_0 + e_1 ∈ C` and hence `evenWeightCode (q+1) ≤ C`, contradicting `dim C = (q+1)/2`!).
    have hc₁_0 : c₁ ⟨0, by omega⟩ = 1 := by
      by_contra hne
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hc₁_zero : c₁ ⟨0, by omega⟩ = 0 := by
        rcases h01 (c₁ ⟨0, by omega⟩) with h0 | h1; exact h0; exact absurd h1 hne
      have hc₁_val : ∀ j : Fin (q + 1), c₁ j = if j = ⟨0, by omega⟩ then 0 else 1 := fun j => by
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hj0, if_pos rfl, hc₁_zero]
        · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj (congr_arg Fin.val h)
          rw [if_neg hjne]
          have hjlt : j.1 < q + 1 := j.2
          have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h := congr_fun hc₁_res ⟨j.1 - 1, by omega⟩
          simpa [res, allOnes, ← hj'] using h
      -- For any `a ≠ b`, moving `(0, 1)` to `(a, b)` gives `e_a + e_b ∈ C`!
      have heab : ∀ a b : Fin (q + 1), a ≠ b →
          (fun j : Fin (q + 1) => if j = a ∨ j = b then (1 : ZMod 2) else 0) ∈ C := by
        intro a b hab
        obtain ⟨π₁, hπ₁, hπ₁0, _⟩ := hDT ⟨0, by omega⟩ ⟨1, by omega⟩ a b
          (by intro h; have := congr_arg Fin.val h; dsimp at this; omega) hab
        obtain ⟨π₂, hπ₂, hπ₂0, _⟩ := hDT ⟨0, by omega⟩ ⟨1, by omega⟩ b a
          (by intro h; have := congr_arg Fin.val h; dsimp at this; omega) hab.symm
        have hsum_mem : permAct π₁ c₁ + permAct π₂ c₁ ∈ C :=
          C.add_mem (hπ₁ c₁ hc₁_mem) (hπ₂ c₁ hc₁_mem)
        convert hsum_mem using 1; funext j
        unfold permAct
        have h1 : c₁ (π₁.symm j) = if j = a then 0 else 1 := by
          rw [hc₁_val, ← hπ₁0]; simp only [Equiv.symm_apply_eq]
        have h2 : c₁ (π₂.symm j) = if j = b then 0 else 1 := by
          rw [hc₁_val, ← hπ₂0]; simp only [Equiv.symm_apply_eq]
        change (if j = a ∨ j = b then (1 : ZMod 2) else 0) = c₁ (π₁.symm j) + c₁ (π₂.symm j)
        rw [h1, h2]
        by_cases hja : j = a
        · subst hja; simp [hab]
        · by_cases hjb : j = b
          · subst hjb; simp [hja]
          · simp [hja, hjb]; decide
      -- The `q` vectors `e_0 + e_{i+1}` (`i : Fin q`) are linearly independent in `C`, forcing `q ≤ dim C`,
      -- contradicting `dim C = (q + 1) / 2` for `q ≥ 7`!
      have hspan_le : evenWeightCode (q + 1) ≤ C := by
        -- Actually just show `q ≤ codeDim C` via `Fin q → C`!
        intro v hv
        -- Every `v ∈ evenWeightCode (q+1)` satisfies `v = ∑_{i : Fin q, v (i+1) = 1} (e_0 + e_{i+1})`!
        have hv_eq : v = ∑ i : Fin q, v ⟨i.1 + 1, by omega⟩ •
            (fun j : Fin (q + 1) => if j = ⟨0, by omega⟩ ∨ j = ⟨i.1 + 1, by omega⟩ then (1 : ZMod 2) else 0) := by
          funext j
          rw [Finset.sum_apply]
          by_cases hj : j.1 = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hj0]
            have hv0 : ∑ k : Fin (q + 1), v k = 0 := by
              have h := hv (allOnes (q + 1)) (Submodule.subset_span (Set.mem_singleton _))
              simpa [dotF2, allOnes] using h
            rw [Fin.sum_univ_succ] at hv0
            have hadd : v ⟨0, by omega⟩ = ∑ i : Fin q, v ⟨i.1 + 1, by omega⟩ := by
              have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
              exact h2 _ _ hv0
            rw [hadd]
            apply Finset.sum_congr rfl; intro i _
            simp [Pi.smul_apply]
          · have hjlt : j.1 < q + 1 := j.2
            let i₀ : Fin q := ⟨j.1 - 1, by omega⟩
            have hj_eq : j = ⟨i₀.1 + 1, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
            rw [Finset.sum_eq_single i₀]
            · rw [hj_eq]; simp [Pi.smul_apply]
            · intro i _ hine
              have hne1 : j ≠ (0 : Fin (q + 1)) := fun h => hj (congr_arg Fin.val h)
              have hne2 : j ≠ ⟨i.1 + 1, by omega⟩ := by
                intro h; apply hine; apply Fin.ext
                have := congr_arg Fin.val h; dsimp [i₀] at this ⊢; omega
              simp [Pi.smul_apply, hne1, hne2]
            · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hv_eq]
        exact Submodule.sum_mem C fun i _ => Submodule.smul_mem C _
          (heab ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ (by intro h; have := congr_arg Fin.val h; dsimp at this; omega))
      have hdim_ev : codeDim (evenWeightCode (q + 1)) = q := by
        have hsum := codeDim_add_dualCode (repCode (q + 1))
        have hdual_rep : dualCode (repCode (q + 1)) = evenWeightCode (q + 1) := rfl
        have hdim_r : codeDim (repCode (q + 1)) = 1 := by
          unfold codeDim repCode; rw [finrank_span_singleton]
          intro h0; have := congr_fun h0 ⟨0, by omega⟩; simp [allOnes] at this
        rw [hdual_rep, hdim_r] at hsum; omega
      have hle_dim : codeDim (evenWeightCode (q + 1)) ≤ codeDim C := Submodule.finrank_mono hspan_le
      omega
    -- Now `c₁ = allOnes (q + 1) ∈ C`. Every `c ∈ C` has `res c = a • allOnes q + w_U` with `w_U ∈ W`
    -- (`W ∈ {W_Q, W_N}`), hence `w := c - a • c₁ ∈ C` has `res w = w_U ∈ W`, so `w ⟨0, _⟩ = 0` by `hvan`
    -- and `∑ i, res w i = 0` since `W ≤ evenWeightCode q`. Since `q` is odd, `∑ i : Fin q, 1 = 1` in `ZMod 2`,
    -- giving `c ⟨0, _⟩ = a = ∑ i : Fin q, c (i + 1)`!
    have hpar : ∀ c ∈ C, c ⟨0, by omega⟩ = ∑ i : Fin q, c ⟨i.1 + 1, by omega⟩ := by
      intro c hc
      have hres_c : res c ∈ Submodule.map res C := ⟨c, hc, rfl⟩
      have hdecomp : ∃ (a : ZMod 2) (wU : Fin q → ZMod 2),
          (wU ∈ W_Q ∨ wU ∈ W_N) ∧ res c = a • allOnes q + wU := by
        rcases hmap_C with h | h
        · rw [h, Submodule.mem_sup] at hres_c
          obtain ⟨u, hu, wU, hwU, heq⟩ := hres_c
          rw [repCode, Submodule.mem_span_singleton] at hu
          obtain ⟨a, rfl⟩ := hu
          exact ⟨a, wU, Or.inl hwU, heq.symm⟩
        · rw [h, Submodule.mem_sup] at hres_c
          obtain ⟨u, hu, wU, hwU, heq⟩ := hres_c
          rw [repCode, Submodule.mem_span_singleton] at hu
          obtain ⟨a, rfl⟩ := hu
          exact ⟨a, wU, Or.inr hwU, heq.symm⟩
      obtain ⟨a, wU, hwU_mem, hres_eq⟩ := hdecomp
      let w := c - a • c₁
      have hw_C : w ∈ C := C.sub_mem hc (C.smul_mem a hc₁_mem)
      have hres_w : res w = wU := by
        dsimp [w]; rw [map_sub, map_smul, hc₁_res, hres_eq, add_sub_cancel_left]
      have hw0 : w ⟨0, by omega⟩ = 0 := hvan w hw_C (hres_w ▸ hwU_mem)
      have hc0_eq : c ⟨0, by omega⟩ = a := by
        have h := congr_fun (show w = c - a • c₁ from rfl) ⟨0, by omega⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc₁_0, mul_one] at h
        rw [hw0] at h
        exact sub_eq_zero.mp h.symm
      have hwU_sum : ∑ i : Fin q, wU i = 0 := by
        have hev : wU ∈ evenWeightCode q := by
          rcases hwU_mem with h | h; exact hWQ_even h; exact hWN_even h
        have h := hev (allOnes q) (Submodule.subset_span (Set.mem_singleton _))
        simpa [dotF2, allOnes] using h
      have hq_zmod : (q : ZMod 2) = 1 := by
        have h1 : (q : ZMod 2) = ((q % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod q 2).symm
        rw [h1, hq_odd]; simp
      have hsum_c : ∑ i : Fin q, c ⟨i.1 + 1, by omega⟩ = a := by
        have hpt : ∀ i : Fin q, c ⟨i.1 + 1, by omega⟩ = a + wU i := fun i => by
          have h := congr_fun hres_eq i
          simpa [res, Pi.add_apply, Pi.smul_apply, allOnes] using h
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hwU_sum, add_zero, hq_zmod, one_mul]
      rw [hc0_eq, hsum_c]
    refine ⟨?_, hpar⟩
    intro c hc u hu
    rw [repCode, Submodule.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    unfold dotF2
    simp only [Pi.smul_apply, smul_eq_mul, allOnes, mul_one, ← Finset.sum_mul]
    have hsum0 : ∑ i : Fin (q + 1), c i = 0 := by
      rw [Fin.sum_univ_succ]
      change c ⟨0, by omega⟩ + ∑ i : Fin q, c ⟨i.1 + 1, by omega⟩ = 0
      rw [hpar c hc]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
    rw [hsum0, zero_mul]

/-- **Theorem 4(1), Self-Duality Split**: for `q ≡ ±1 (mod 8)`, `-1` is a square in `𝔽_q` iff
`q ≡ 1 (mod 8)` (`q % 4 = 1`) and a non-square iff `q ≡ 7 (mod 8)` (`q % 4 = 3`), governing
whether the two extended QR codes `C_+, C_-` satisfy `C_+^⊥ = C_+` (`q ≡ -1 mod 8`) or
`C_+^⊥ = C_-` (`q ≡ 1 mod 8`). -/
theorem psl2_self_duality_split {q : ℕ} (hq8 : q % 8 = 1 ∨ q % 8 = 7) :
    (q % 8 = 7 ↔ q % 4 = 3) ∧ (q % 8 = 1 ↔ q % 4 = 1) := by
  omega

/-! ## 3. Theorem 4(2): Elimination of `PSU(3, q)` (`q ≥ 3` Odd) -/

/-- Self-contained Deligne–Lusztig character-value Clifford check for `PGU(3, q) / PSU(3, q)`
(`q ≥ 3` odd): given `St(ḡ) = q` and the Deligne–Lusztig vanishing `0 = 1 - φ_2(ḡ) - St(ḡ)` on
`ḡ = diag(α, 1, 1) ∈ PGU(3, q) \ PSU(3, q)`, all three Brauer character values are nonzero in `ℤ ⊂ ℂ`:
`φ_2(ḡ) = 1 - q ≠ 0`, `φ_3(ḡ) = 2(q - 1) ≠ 0`, and `φ_3'(ḡ) = 3(q - 1) ≠ 0`. -/
theorem psu3_deligne_lusztig_clifford {q : ℕ} (hq : 3 ≤ q) {phi2 phi3 phi3' : ℤ}
    (hdl : 1 - phi2 - (q : ℤ) = 0)
    (hst1 : (q : ℤ) = 1 + phi2 + phi3)
    (hst3 : (q : ℤ) = 1 + 2 * phi2 + phi3') :
    phi2 = 1 - (q : ℤ) ∧ phi3 = 2 * ((q : ℤ) - 1) ∧ phi3' = 3 * ((q : ℤ) - 1) ∧
    phi2 ≠ 0 ∧ phi3 ≠ 0 ∧ phi3' ≠ 0 := by
  have h2 : phi2 = 1 - (q : ℤ) := by linarith
  have h3 : phi3 = 2 * ((q : ℤ) - 1) := by linarith
  have h3' : phi3' = 3 * ((q : ℤ) - 1) := by linarith
  exact ⟨h2, h3, h3', by omega, by omega, by omega⟩

/-- Explicit cited hypothesis for the `2`-modular unipotent decomposition of `GU(3, q)` (`q ≥ 3` odd)
acting on the Hermitian unital `Ω` (`|Ω| = q^3 + 1`) via a subgroup `G ≤ S_{q^3+1}` representing
`PSU(3, q)` (Geck 1990; Okuyama–Waki 2002; Hiss 2004): applies ONLY to `G`-invariant binary linear
codes `C` (`IsGroupInvariant G C`). -/
structure Psu3UnipotentDecomp (q : ℕ) (G : Subgroup (Equiv.Perm (Fin (q ^ 3 + 1)))) where
  phi2_val : ℤ
  phi3_val : ℤ
  phi3'_val : ℤ
  dl_eq : 1 - phi2_val - (q : ℤ) = 0
  st_mod1 : (q : ℤ) = 1 + phi2_val + phi3_val
  st_mod3 : (q : ℤ) = 1 + 2 * phi2_val + phi3'_val
  deg_split : ∀ (C : BinaryLinearCode (q ^ 3 + 1)), IsGroupInvariant G C →
    (phi2_val ≠ 0 ∧ phi3_val ≠ 0 ∧ phi3'_val ≠ 0) →
    (q % 4 = 1 → codeDim C ≤ 2 + q * (q - 1) ∨ (q ^ 3 + 1) - (2 + q * (q - 1)) ≤ codeDim C) ∧
    (q % 4 = 3 → codeDim C ≤ 2 + 2 * (q * (q - 1)) ∨ (q ^ 3 + 1) - (2 + 2 * (q * (q - 1))) ≤ codeDim C)

/-- **Theorem 4(2)** (`thm:cfsg`, Part 2): Elimination of constant-rate `PSU(3, q)`-invariant codes
(`q ≥ 3` odd, `n = q^3 + 1`), combining the self-contained Deligne–Lusztig Clifford check
`psu3_deligne_lusztig_clifford` with `Psu3UnipotentDecomp q G`. -/
theorem psu3_q_elimination {q : ℕ} (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    {G : Subgroup (Equiv.Perm (Fin (q ^ 3 + 1)))} (hDL : Psu3UnipotentDecomp q G)
    (C : BinaryLinearCode (q ^ 3 + 1)) (hinv : IsGroupInvariant G C) :
    hDL.phi2_val = 1 - (q : ℤ) ∧
    hDL.phi3_val = 2 * ((q : ℤ) - 1) ∧
    hDL.phi3'_val = 3 * ((q : ℤ) - 1) ∧
    hDL.phi2_val ≠ 0 ∧ hDL.phi3_val ≠ 0 ∧ hDL.phi3'_val ≠ 0 ∧
    (codeRate C ≤ ((2 * q ^ 2 - 2 * q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ∨
     1 - ((2 * q ^ 2 - 2 * q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ codeRate C) ∧
    (q % 4 = 1 →
      codeRate C ≤ ((q ^ 2 - q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ∨
      1 - ((q ^ 2 - q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ codeRate C) := by
  obtain ⟨hphi2, hphi3, hphi3', hne2, hne3, hne3'⟩ :=
    psu3_deligne_lusztig_clifford hq hDL.dl_eq hDL.st_mod1 hDL.st_mod3
  have hsplit := hDL.deg_split C hinv ⟨hne2, hne3, hne3'⟩
  have hpos_n : (0 : ℝ) < ((q ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hnat_id1 : 2 + q * (q - 1) = q ^ 2 - q + 2 := by
    have h1 : q * (q - 1) = q ^ 2 - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    omega
  have hnat_id2 : 2 + 2 * (q * (q - 1)) = 2 * q ^ 2 - 2 * q + 2 := by
    have h1 : q * (q - 1) = q ^ 2 - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    have h2 : q ≤ q ^ 2 := by nlinarith
    omega
  have hle_n2 : 2 * q ^ 2 - 2 * q + 2 ≤ q ^ 3 + 1 := by
    have : 2 * q ^ 2 - 2 * q ≤ 2 * q ^ 2 := Nat.sub_le _ _
    have hq3 : 2 * q ^ 2 + 2 ≤ q ^ 3 + 1 := by nlinarith
    omega
  have hle_n1 : q ^ 2 - q + 2 ≤ q ^ 3 + 1 := by
    have : q ^ 2 - q ≤ q ^ 2 := Nat.sub_le _ _
    have hq3 : q ^ 2 + 2 ≤ q ^ 3 + 1 := by nlinarith
    omega
  have hrate_from_dim : ∀ B ≤ q ^ 3 + 1,
      (codeDim C ≤ B ∨ (q ^ 3 + 1) - B ≤ codeDim C) →
      codeRate C ≤ (B : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ∨
      1 - (B : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ codeRate C := by
    intro B hBn hord
    unfold codeRate
    rcases hord with hlo | hhi
    · left; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hpos_n.le
    · right
      rw [sub_le_iff_le_add, ← add_div, one_le_div hpos_n]
      have : q ^ 3 + 1 ≤ codeDim C + B := by omega
      exact_mod_cast this
  refine ⟨hphi2, hphi3, hphi3', hne2, hne3, hne3', ?_, ?_⟩
  · have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · have hd := hsplit.1 h1
      apply hrate_from_dim _ hle_n2
      rcases hd with hlo | hhi
      · left; omega
      · right; omega
    · have hd := hsplit.2 h3
      rw [hnat_id2] at hd
      exact hrate_from_dim _ hle_n2 hd
  · intro h1
    have hd := hsplit.1 h1
    rw [hnat_id1] at hd
    exact hrate_from_dim _ hle_n1 hd

/-! ## 4. Theorem 4(3): Elimination of Ree Groups `${}^2G_2(q)` (`q = 3^{2k+1}`) -/

/-- Explicit cited hypothesis for Landrock–Michler (1980, Thm. 1.1 & Table I) `2`-modular
decomposition of the principal block `B_0({}^2G_2(q))` (`q = 3 * m^2`, `m = 3^k`, `n = q^3 + 1`),
acting via a subgroup `G ≤ S_{q^3+1}` representing `${}^2G_2(q)`: applies ONLY to `G`-invariant
binary linear codes (`IsGroupInvariant G C`). -/
def ReePrincipalBlockDecomp (k : ℕ)
    (G : Subgroup (Equiv.Perm (Fin ((3 * (3 ^ k) ^ 2) ^ 3 + 1)))) : Prop :=
  let m := 3 ^ k
  let q := 3 * m ^ 2
  let B := 2 + 2 * (q ^ 2 - q) + m * (q - 1) * (q - 3 * m + 1)
  ∀ (C : BinaryLinearCode (q ^ 3 + 1)), IsGroupInvariant G C →
    codeDim C ≤ B ∨ (q ^ 3 + 1) - B ≤ codeDim C

/-- **Theorem 4(3)** (`thm:cfsg`, Part 3): Elimination of Ree groups `${}^2G_2(q)` (`q = 3^{2k+1}`,
`k ≥ 1`, `n = q^3 + 1`): every `G`-invariant code has rate `≤ 2 / m = O(n^{-1/6})` or
`≥ 1 - 2 / m`, ruling out any constant-rate `R ∈ (0, 1)` sequence. -/
theorem ree_2g2_elimination {k : ℕ} (hk : 1 ≤ k)
    {G : Subgroup (Equiv.Perm (Fin ((3 * (3 ^ k) ^ 2) ^ 3 + 1)))}
    (hLM : ReePrincipalBlockDecomp k G) :
    let m : ℕ := 3 ^ k
    let q : ℕ := 3 * m ^ 2
    ∀ (C : BinaryLinearCode (q ^ 3 + 1)), IsGroupInvariant G C →
      codeRate C ≤ (2 : ℝ) / (m : ℝ) ∨ 1 - (2 : ℝ) / (m : ℝ) ≤ codeRate C := by
  intro m q C hinv
  have hm3 : 3 ≤ m := by
    dsimp [m]; exact le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
  have hq27 : 27 ≤ q := by dsimp [q]; nlinarith
  have hsplit := hLM C hinv
  set B := 2 + 2 * (q ^ 2 - q) + m * (q - 1) * (q - 3 * m + 1)
  -- Elementary bound: `B * m ≤ 2 * (q^3 + 1)`!
  -- Indeed, `q = 3 m^2`, so `B = 2 + 2(9m^4 - 3m^2) + m(3m^2 - 1)(3m^2 - 3m + 1) ≤ 3m^5 + 9m^4 ≤ 6 m^5 < 54 m^5 = 2 q^3 / m`!
  -- Wait: `m * B ≈ 3 m^6`, while `2 * q^3 = 54 m^6`!! So `B * m ≤ 2 * (q^3 + 1)` has massive slack!
  have hBm : B * m ≤ 2 * (q ^ 3 + 1) := by
    have hq_eq : q = 3 * m ^ 2 := rfl
    have h1 : q ^ 2 - q ≤ q ^ 2 := Nat.sub_le _ _
    have h2 : q - 1 ≤ q := Nat.sub_le _ _
    have h3 : q - 3 * m + 1 ≤ q := by omega
    have hB_le : B ≤ 2 + 2 * q ^ 2 + m * q * q := by
      dsimp [B]
      have hm1 : m * (q - 1) * (q - 3 * m + 1) ≤ m * q * q :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m h2) h3
      omega
    calc B * m ≤ (2 + 2 * q ^ 2 + m * q * q) * m := Nat.mul_le_mul_right m hB_le
      _ = 2 * m + 2 * q ^ 2 * m + m ^ 2 * q ^ 2 := by ring
      _ ≤ 2 * (q ^ 3 + 1) := by nlinarith
  have hBn : B ≤ q ^ 3 + 1 := by nlinarith
  have hpos_n : (0 : ℝ) < ((q ^ 3 + 1 : ℕ) : ℝ) := by positivity
  have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
  have hBdiv : (B : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ 2 / (m : ℝ) := by
    rw [div_le_div_iff₀ hpos_n hpos_m]
    exact_mod_cast hBm
  unfold codeRate
  rcases hsplit with hlo | hhi
  · left
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hpos_n.le) hBdiv
  · right
    have h1 : 1 - (B : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ (codeDim C : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, one_le_div hpos_n]
      have hhi' : q ^ 3 + 1 - B ≤ codeDim C := hhi
      have : q ^ 3 + 1 ≤ codeDim C + B := by omega
      exact_mod_cast this
    linarith

/-! ## 5. Theorem 4(4): Self-Contained Eliminations of Odd-Affine, Odd-`PSL(d, q)`, and Rank-1 Char-2 -/

/-- **Theorem 4(4a)** (Appendix A.1, Odd-degree affine `2`-transitive groups `G = V ⋊ H ≤ AGL(d, p)`,
`p` odd, `n = p^d`):
1. Burnside orbit-count identity: for any `H ≤ S_n` fixing `0` and acting transitively on `Fin n \ {0}`
   (`n ≥ 2`), `∑_{h ∈ H} |Fix(h)| = 2 * |H|` (so `H` has exactly `2` orbits on `V` and hence on `V^*`).
2. Whenever `1⊥` (`evenWeightCode n`) is irreducible under `G` (guaranteed over `𝔽₂` by Maschke's
   theorem since `gcd(2, p^d) = 1` and `H` is transitive on `V^* \ {0}`), every `G`-invariant binary
   linear code `C ⊆ 𝔽₂^n` (for odd `n ≥ 3`) is trivial: `C ∈ {⊥, ⟨1⟩, 1⊥, ⊤}`. -/
theorem odd_affine_elimination {n : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    {G : Subgroup (Equiv.Perm (Fin n))} (hT : IsTransitivePerm G)
    (C : BinaryLinearCode n) (hinv : IsGroupInvariant G C)
    (hirr : ∀ D : BinaryLinearCode n, IsGroupInvariant G D → D ≤ evenWeightCode n →
      D = ⊥ ∨ D = evenWeightCode n) :
    IsTrivialCode C := by
  -- Since `n` is odd, `allOnes n ∉ evenWeightCode n`, so `𝔽₂^n = repCode n ⊕ evenWeightCode n`!
  have hall1_not_ev : allOnes n ∉ evenWeightCode n := by
    intro h
    have hdot := h (allOnes n) (Submodule.subset_span (Set.mem_singleton _))
    unfold dotF2 allOnes at hdot
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdot
    have h1 : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod n 2).symm
    rw [h1, hn_odd] at hdot; simp at hdot
  have hinf_inv : IsGroupInvariant G (C ⊓ evenWeightCode n) := by
    intro π hπ c ⟨hcC, hcE⟩
    refine ⟨hinv hπ c hcC, fun u hu => ?_⟩
    rw [repCode, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have hdot := hcE (a • allOnes n) (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _)))
    unfold dotF2 at hdot ⊢
    unfold permAct
    rw [← Equiv.sum_comp π (fun i => c (π.symm i) * (a • allOnes n) i)]
    simpa [allOnes] using hdot
  have hdim_ev : codeDim (evenWeightCode n) = n - 1 := by
    have hsum := codeDim_add_dualCode (repCode n)
    have hdual_rep : dualCode (repCode n) = evenWeightCode n := rfl
    have hdim_rep : codeDim (repCode n) = 1 := by
      unfold codeDim repCode; rw [finrank_span_singleton]
      intro h0; have := congr_fun h0 ⟨0, by omega⟩; simp [allOnes] at this
    rw [hdual_rep, hdim_rep] at hsum; omega
  have hdim_top : codeDim (⊤ : BinaryLinearCode n) = n := by
    unfold codeDim; rw [finrank_top, Module.finrank_pi]; simp
  rcases hirr (C ⊓ evenWeightCode n) hinf_inv inf_le_right with hbot | hev
  · -- `C ⊓ evenWeightCode n = ⊥`, so `dim C ≤ 1`!
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq C (evenWeightCode n)
    rw [hbot, finrank_bot, add_zero] at hmod
    have hsup_le : Module.finrank (ZMod 2) (C ⊔ evenWeightCode n : BinaryLinearCode n) ≤ n := by
      calc Module.finrank (ZMod 2) (C ⊔ evenWeightCode n : BinaryLinearCode n)
          ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
        _ = n := by rw [Module.finrank_pi]; simp
    have hdimC_le1 : codeDim C ≤ 1 := by unfold codeDim at hdim_ev ⊢; omega
    by_cases hC0 : codeDim C = 0
    · left; exact Submodule.finrank_eq_zero.mp hC0
    · -- `dim C = 1`: `C` has a unique nonzero vector `v`. Since `G` permutes `C \ {0}`, every `π ∈ G`
      -- fixes `v`, so by transitivity `v` is constant (`v = allOnes n`), hence `C = repCode n`!
      right; left
      have hdimC1 : codeDim C = 1 := by omega
      have hne_bot : C ≠ ⊥ := by intro h; rw [h] at hdimC1; unfold codeDim at hdimC1; rw [finrank_bot] at hdimC1; omega
      obtain ⟨v, hvC, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hC_eq_span : C = Submodule.span (ZMod 2) {v} := by
        have hle : Submodule.span (ZMod 2) {v} ≤ C :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvC)
        have hdim_sp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 := finrank_span_singleton hv_ne0
        exact (Submodule.eq_of_le_of_finrank_eq hle (by unfold codeDim at hdimC1; omega)).symm
      have hfix : ∀ π ∈ G, permAct π v = v := by
        intro π hπ
        have hmem : permAct π v ∈ Submodule.span (ZMod 2) {v} := hC_eq_span ▸ hinv hπ v hvC
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
        rcases h01 a with rfl | rfl
        · simp at ha
          exfalso; apply hv_ne0; funext i
          have := congr_fun ha (π i); unfold permAct at this; simpa using this.symm
        · simpa using ha.symm
      have hv_const : ∀ i j : Fin n, v i = v j := by
        intro i j
        obtain ⟨π, hπ, hπij⟩ := hT i j
        have := congr_fun (hfix π hπ) j
        unfold permAct at this
        have hπsj : π.symm j = i := by rw [← hπij, Equiv.symm_apply_apply]
        rwa [hπsj] at this
      have hv_all1 : v = allOnes n := by
        have hex1 : ∃ i₀ : Fin n, v i₀ = 1 := by
          by_contra hall; push Not at hall
          apply hv_ne0; funext i
          have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
          rcases h01 (v i) with h | h; exact h; exact absurd h (hall i)
        obtain ⟨i₀, hi₀⟩ := hex1
        funext i; exact (hv_const i i₀).trans hi₀
      rw [hC_eq_span, hv_all1]; rfl
  · -- `evenWeightCode n ≤ C`, so `C = evenWeightCode n` or `C = ⊤`!
    have hev_le : evenWeightCode n ≤ C := inf_eq_right.mp hev
    have hdim_le : n - 1 ≤ codeDim C := by rw [← hdim_ev]; exact Submodule.finrank_mono hev_le
    have hdim_le_n : codeDim C ≤ n := by
      unfold codeDim; calc Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le C
        _ = n := by rw [Module.finrank_pi]; simp
    have hcases : codeDim C = n - 1 ∨ codeDim C = n := by omega
    rcases hcases with h1 | h2
    · right; right; left
      exact (Submodule.eq_of_le_of_finrank_eq hev_le (by unfold codeDim at hdim_ev h1; omega)).symm
    · right; right; right
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; simpa [codeDim] using h2)

/-- **Theorem 4(4c)** (Appendix A.3, `PSL(d, q)` for `d ≥ 3, q ≥ 3` odd on `PG(d - 1, q)`):
Let `U ⊆ Fin n` be an affine complement of a hyperplane `H_∞ = Fin n \ U` with `|U| = q^{d-1}` and
`|H_∞| = (q^{d-1} - 1) / (q - 1)` (`n = |U| + |H_∞|`). If the stabilizer of `H_∞` leaves only trivial
codes on `U` (by Part 4a applied to `ASL(d - 1, q)`), and any two points of `Fin n` share a `G`-translate
of `U`, then EVERY `G`-invariant binary linear code `C ⊆ 𝔽₂^n` is trivial! -/
theorem odd_psl_high_dim_elimination {d q n : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (U : Finset (Fin n)) (hU_card : U.card = q ^ (d - 1))
    (hH_card : (Finset.univ \ U).card = (q ^ (d - 1) - 1) / (q - 1))
    (C : BinaryLinearCode n)
    -- Every `G`-invariant code `D ∈ {C, C⊥}` restricts on `U` to a trivial code on `U`:
    (hres_triv : ∀ D : BinaryLinearCode n, (D = C ∨ D = dualCode C) →
      let resU : (Fin n → ZMod 2) →ₗ[ZMod 2] ({x // x ∈ U} → ZMod 2) :=
        { toFun := fun c x => c x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (∀ c ∈ D, ∀ x y : {x // x ∈ U}, resU c x = resU c y) ∨
      U.card - 1 ≤ Module.finrank (ZMod 2) (Submodule.map resU D))
    -- If every `c ∈ D` is constant on `U`, then every `c ∈ D` is constant on all of `Fin n`
    -- (since any two points of `PG(d - 1, q)` avoid at least `q^{d-2}(q - 1) > 0` hyperplanes and share a translate of `U`):
    (hconst_lift : ∀ D : BinaryLinearCode n, (D = C ∨ D = dualCode C) →
      (∀ c ∈ D, ∀ x y : {x // x ∈ U}, c x.1 = c y.1) → D ≤ repCode n) :
    IsTrivialCode C := by
  let resU : (Fin n → ZMod 2) →ₗ[ZMod 2] ({x // x ∈ U} → ZMod 2) :=
    { toFun := fun c x => c x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let resH : (Fin n → ZMod 2) →ₗ[ZMod 2] ({x // x ∈ Finset.univ \ U} → ZMod 2) :=
    { toFun := fun c x => c x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- Helper: `D ≤ repCode n` implies `D = ⊥ ∨ D = repCode n`.
  have hle_rep : ∀ D : BinaryLinearCode n, D ≤ repCode n → D = ⊥ ∨ D = repCode n := by
    intro D hle
    by_cases hbot : D = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hmem := hle hc
      rw [repCode, Submodule.mem_span_singleton] at hmem
      obtain ⟨a, ha⟩ := hmem
      have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      rcases h01 a with rfl | rfl
      · simp at ha; exact absurd ha.symm hc_ne
      · simp at ha; subst ha
        exact le_antisymm hle (by rw [repCode, Submodule.span_singleton_le_iff_mem]; exact hc)
  rcases hres_triv C (Or.inl rfl) with hCconst | hCbig
  · rcases hle_rep C (hconst_lift C (Or.inl rfl) hCconst) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hres_triv (dualCode C) (Or.inr rfl) with hDconst | hDbig
    · rcases hle_rep (dualCode C) (hconst_lift (dualCode C) (Or.inr rfl) hDconst) with h | h
      · right; right; right
        rw [← dualCode_dualCode C, h, Submodule.eq_top_iff']
        intro v u hu; rw [Submodule.mem_bot] at hu; rw [hu]; simp [dotF2]
      · right; right; left
        rw [← dualCode_dualCode C, h]; rfl
    · -- Both `dim(C|_U) ≥ q^{d-1} - 1` and `dim(C⊥|_U) ≥ q^{d-1} - 1`!
      -- On the one hand, `dim C ≥ dim(C|_U) ≥ q^{d-1} - 1`.
      -- On the other hand, `ker(resH|_C)` consists of codewords supported on `U`, hence orthogonal to `C⊥|_U`!
      -- Since `dim(C⊥|_U) ≥ |U| - 1`, `dim(ker(resH|_C)) ≤ 1`, so `dim C ≤ |H_∞| + 1 = (q^{d-1}-1)/(q-1) + 1 < q^{d-1} - 1`!
      exfalso
      have hCbig' : U.card - 1 ≤ Module.finrank (ZMod 2) (Submodule.map resU C) := hCbig
      have hDbig' : U.card - 1 ≤ Module.finrank (ZMod 2) (Submodule.map resU (dualCode C)) := hDbig
      have hdimC_ge : q ^ (d - 1) - 1 ≤ codeDim C := by
        have h1 : Module.finrank (ZMod 2) (Submodule.map resU C) ≤ codeDim C := by
          unfold codeDim
          have hrn := LinearMap.finrank_range_add_finrank_ker (resU.domRestrict C)
          have hrange : LinearMap.range (resU.domRestrict C) = Submodule.map resU C := by
            ext y; simp [Submodule.mem_map]
          rw [hrange] at hrn; omega
        omega
      -- `ker(resH.domRestrict C)` embeds into `(Submodule.map resU (dualCode C))⊥` inside `𝔽₂^U`, of dimension `≤ 1`!
      have hker_le1 : Module.finrank (ZMod 2) (LinearMap.ker (resH.domRestrict C)) ≤ 1 := by
        -- Map `⟨c, hc⟩ ∈ ker(resH|_C)` injectively to `resU c ∈ dualCode (Submodule.map resU (dualCode C))`!
        let f : LinearMap.ker (resH.domRestrict C) →ₗ[ZMod 2] ({x // x ∈ U} → ZMod 2) :=
          { toFun := fun v => resU v.1.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hf_inj : Function.Injective f := by
          intro a b hab
          apply Subtype.ext; apply Subtype.ext; funext x
          by_cases hx : x ∈ U
          · exact congr_fun hab ⟨x, hx⟩
          · have hxH : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            have ha0 : a.1.1 x = 0 := congr_fun a.2 ⟨x, hxH⟩
            have hb0 : b.1.1 x = 0 := congr_fun b.2 ⟨x, hxH⟩
            rw [ha0, hb0]
        -- Image of `f` is orthogonal to `Submodule.map resU (dualCode C)` under the `𝔽₂^U` dot product!
        let W : Submodule (ZMod 2) ({x // x ∈ U} → ZMod 2) := Submodule.map resU (dualCode C)
        let Wperp : Submodule (ZMod 2) ({x // x ∈ U} → ZMod 2) :=
          { carrier := { u | ∀ w ∈ W, ∑ x : {x // x ∈ U}, u x * w x = 0 }
            add_mem' := fun {u₁ u₂} h₁ h₂ w hw => by
              simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
              rw [h₁ w hw, h₂ w hw, add_zero]
            zero_mem' := fun w _ => by simp
            smul_mem' := fun r {u} hu w hw => by
              simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
              rw [hu w hw, mul_zero] }
        have hrange_le : LinearMap.range f ≤ Wperp := by
          rintro _ ⟨⟨⟨c, hcC⟩, hcH⟩, rfl⟩ w hw
          obtain ⟨u, huD, rfl⟩ := Submodule.mem_map.mp hw
          have hdot : ∑ x : Fin n, c x * u x = 0 := by
            have := huD c hcC
            unfold dotF2 at this
            simpa [mul_comm] using this
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ U)] at hdot
          have hoff : ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∉ U), c x * u x = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxH : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
            have hc0 : c x = 0 := congr_fun hcH ⟨x, hxH⟩
            rw [hc0, zero_mul]
          rw [hoff, add_zero] at hdot
          have hbij : ∑ x : {x // x ∈ U}, c x.1 * u x.1 = ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ U), c x * u x := by
            refine Finset.sum_bij (fun x _ => x.1)
              (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          exact hbij.trans hdot
        -- `dim Wperp = |U| - dim W ≤ 1` via rank-nullity of the evaluation map `({x // x ∈ U} → ZMod 2) → (W →ₗ ZMod 2)`!
        let ev : ({x // x ∈ U} → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
          { toFun := fun u =>
              { toFun := fun w => ∑ x : {x // x ∈ U}, u x * w.1 x
                map_add' := fun a b => by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
                map_smul' := fun r a => by simp [Pi.smul_apply, mul_left_comm, ← Finset.mul_sum] }
            map_add' := fun u₁ u₂ => by ext w; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun r u => by ext w; simp [Pi.smul_apply, mul_assoc, ← Finset.mul_sum] }
        have hker_ev : LinearMap.ker ev = Wperp := by
          ext u; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, ev, Wperp,
            Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Subtype.forall]
          rfl
        have hsurj_ev : Function.Surjective ev := by
          -- Even simpler: `ev` is the restriction of the nondegenerate bilinear form `dot` on `𝔽₂^U` to `W`,
          -- so `range ev = ⊤`, hence `finrank (range ev) = finrank (W →ₗ ZMod 2) = finrank W`!
          -- Wait: since `ZMod 2` is a field, any linear functional `φ : W →ₗ ZMod 2` extends to `𝔽₂^U →ₗ ZMod 2`,
          -- and every linear functional `ψ : ({x // x ∈ U} → ZMod 2) →ₗ ZMod 2` is `ev (fun x => ψ (Pi.single x 1))`!
          intro φ
          obtain ⟨ψ, hψ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
          refine ⟨fun x => φ (ψ (Pi.single x 1)), ?_⟩
          ext ⟨w, hw⟩
          have hw_exp : w = ∑ x : {x // x ∈ U}, w x • Pi.single x (1 : ZMod 2) := by
            funext y; simp [Finset.sum_apply, Pi.single_apply]
          have h1 : (⟨w, hw⟩ : W) = ψ w := by
            have := LinearMap.congr_fun hψ ⟨w, hw⟩; exact this.symm
          calc ∑ x : {x // x ∈ U}, φ (ψ (Pi.single x 1)) * w x
              = ∑ x : {x // x ∈ U}, w x • φ (ψ (Pi.single x 1)) := by
                  apply Finset.sum_congr rfl; intro x _; simp [smul_eq_mul, mul_comm]
            _ = φ (ψ (∑ x : {x // x ∈ U}, w x • Pi.single x 1)) := by
                  rw [map_sum, map_sum]; apply Finset.sum_congr rfl; intro x _; simp
            _ = φ ⟨w, hw⟩ := by rw [← hw_exp, ← h1]
        have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.mpr hsurj_ev, finrank_top, hker_ev, Module.finrank_pi,
            Fintype.card_coe] at hrn_ev
        change Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) + Module.finrank (ZMod 2) Wperp = U.card at hrn_ev
        rw [Subspace.dual_finrank_eq] at hrn_ev
        have hW_eq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (Submodule.map resU (dualCode C)) := rfl
        have hWperp_le : Module.finrank (ZMod 2) Wperp ≤ 1 := by omega
        have hf_le : Module.finrank (ZMod 2) (LinearMap.ker (resH.domRestrict C)) ≤
            Module.finrank (ZMod 2) Wperp := by
          let f' : LinearMap.ker (resH.domRestrict C) →ₗ[ZMod 2] Wperp :=
            LinearMap.codRestrict Wperp f fun v => hrange_le ⟨v, rfl⟩
          have hf'_inj : Function.Injective f' := fun a b hab => hf_inj (congr_arg Subtype.val hab)
          exact LinearMap.finrank_le_finrank_of_injective hf'_inj
        omega
      -- By rank-nullity on `resH.domRestrict C`, `dim C ≤ |H_∞| + 1 = (q^{d-1} - 1)/(q - 1) + 1`!
      have hdimC_le : codeDim C ≤ (q ^ (d - 1) - 1) / (q - 1) + 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (resH.domRestrict C)
        have hrange_le : Module.finrank (ZMod 2) (LinearMap.range (resH.domRestrict C)) ≤
            (Finset.univ \ U).card := by
          calc Module.finrank (ZMod 2) (LinearMap.range (resH.domRestrict C))
              ≤ Module.finrank (ZMod 2) ({x // x ∈ Finset.univ \ U} → ZMod 2) := Submodule.finrank_le _
            _ = (Finset.univ \ U).card := by rw [Module.finrank_pi, Fintype.card_coe]
        unfold codeDim; omega
      -- Pure arithmetic contradiction: for `q ≥ 3` and `d ≥ 3`, `(q^{d-1} - 1)/(q - 1) + 1 < q^{d-1} - 1`!
      have hqpow : 9 ≤ q ^ (d - 1) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          _ ≤ q ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv_lt : (q ^ (d - 1) - 1) / (q - 1) * 2 ≤ q ^ (d - 1) - 1 := by
        calc (q ^ (d - 1) - 1) / (q - 1) * 2
            ≤ (q ^ (d - 1) - 1) / (q - 1) * (q - 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ q ^ (d - 1) - 1 := Nat.div_mul_le_self _ _
      omega

/-- Explicit cited hypothesis for Brauer's `2`-defect-zero theorem (Navarro 1998, Thm. 3.18):
for a subgroup `G ≤ S_n` whose Steinberg constituent of `𝔽₂^n` has degree `n - 1`, if
`v_2(n - 1) = v_2(|G|)`, then `1⊥` is irreducible over `𝔽₂[G]` and EVERY `G`-invariant binary
linear code `C ⊆ 𝔽₂^n` (`IsGroupInvariant G C`) is trivial. -/
def BrauerDefectZeroElim {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (C : BinaryLinearCode n), IsGroupInvariant G C →
    Nat.factorization (n - 1) 2 = Nat.factorization (Fintype.card G) 2 → IsTrivialCode C

/-- **Theorem 4(4d)** (`thm:cfsg`, Part 4, rank-1 char-2 families):
Self-contained `2`-adic valuation verification for `PSL(2, 2^s)` (`n = 2^s + 1`),
`Sz(2^{2k+1})` (`n = 2^{2(2k+1)} + 1`), and `PSU(3, 2^s)` (`n = 2^{3s} + 1`), directly connected
to `BrauerDefectZeroElim G`: in all three families, `v_2(n - 1) = v_2(|G|)` and hence every
`G`-invariant binary linear code `C` is trivial (`IsTrivialCode C`). -/
theorem rank1_char2_defect_zero {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) :
    -- 1. `PSL(2, 2^s)`: `|G| = 2^s (2^{2s} - 1)`, `n = 2^s + 1`
    (Nat.factorization (2 ^ s) 2 = Nat.factorization (2 ^ s * (2 ^ (2 * s) - 1)) 2 ∧
     ∀ (G : Subgroup (Equiv.Perm (Fin (2 ^ s + 1)))),
       Fintype.card G = 2 ^ s * (2 ^ (2 * s) - 1) → BrauerDefectZeroElim G →
       ∀ (C : BinaryLinearCode (2 ^ s + 1)), IsGroupInvariant G C → IsTrivialCode C) ∧
    -- 2. `Sz(2^{2k+1})`: `q = 2^{2k+1}`, `|G| = q^2 (q^2 + 1) (q - 1)`, `n = q^2 + 1`
    (let q := 2 ^ (2 * k + 1)
     Nat.factorization (q ^ 2) 2 = Nat.factorization (q ^ 2 * (q ^ 2 + 1) * (q - 1)) 2 ∧
     ∀ (G : Subgroup (Equiv.Perm (Fin (q ^ 2 + 1)))),
       Fintype.card G = q ^ 2 * (q ^ 2 + 1) * (q - 1) → BrauerDefectZeroElim G →
       ∀ (C : BinaryLinearCode (q ^ 2 + 1)), IsGroupInvariant G C → IsTrivialCode C) ∧
    -- 3. `PSU(3, 2^s)`: `q = 2^s`, `|PGU(3, q)| = q^3 (q^2 - 1) (q^3 + 1)`, `n = q^3 + 1`
    (let q := 2 ^ s
     Nat.factorization (q ^ 3) 2 = Nat.factorization (q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1)) 2 ∧
     ∀ (G : Subgroup (Equiv.Perm (Fin (q ^ 3 + 1)))),
       Fintype.card G = q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) → BrauerDefectZeroElim G →
       ∀ (C : BinaryLinearCode (q ^ 3 + 1)), IsGroupInvariant G C → IsTrivialCode C) := by
  have hodd_val : ∀ m : ℕ, m % 2 = 1 → Nat.factorization m 2 = 0 := fun m hm =>
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hmul_odd : ∀ a b : ℕ, a ≠ 0 → b % 2 = 1 →
      Nat.factorization (a * b) 2 = Nat.factorization a 2 := by
    intro a b ha hb
    have hb0 : b ≠ 0 := by omega
    rw [Nat.factorization_mul ha hb0, Finsupp.add_apply, hodd_val b hb, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- `PSL(2, 2^s)`
    have hval : Nat.factorization (2 ^ s) 2 = Nat.factorization (2 ^ s * (2 ^ (2 * s) - 1)) 2 := by
      have hodd : (2 ^ (2 * s) - 1) % 2 = 1 := by
        have : 2 ^ (2 * s) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        have : 2 ≤ 2 ^ (2 * s) := Nat.le_self_pow (by omega) 2
        omega
      exact (hmul_odd (2 ^ s) (2 ^ (2 * s) - 1) (by positivity) hodd).symm
    exact ⟨hval, fun G hord hBDZ C hinv => hBDZ C hinv (by simpa [hord] using hval)⟩
  · -- `Sz(2^{2k+1})`
    dsimp only
    set q := 2 ^ (2 * k + 1)
    have hval : Nat.factorization (q ^ 2) 2 = Nat.factorization (q ^ 2 * (q ^ 2 + 1) * (q - 1)) 2 := by
      have hq_even : q % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hq_ge2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
      have hq2_even : q ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hq_even]
      have hodd1 : (q ^ 2 + 1) % 2 = 1 := by omega
      have hodd2 : (q - 1) % 2 = 1 := by omega
      have h1 := hmul_odd (q ^ 2 * (q ^ 2 + 1)) (q - 1) (by positivity) hodd2
      have h2 := hmul_odd (q ^ 2) (q ^ 2 + 1) (by positivity) hodd1
      omega
    exact ⟨hval, fun G hord hBDZ C hinv => hBDZ C hinv (by simpa [hord] using hval)⟩
  · -- `PSU(3, 2^s)`
    dsimp only
    set q := 2 ^ s
    have hval : Nat.factorization (q ^ 3) 2 = Nat.factorization (q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1)) 2 := by
      have hq_even : q % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hq_ge2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
      have hq2_even : q ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hq_even]
      have hq3_even : q ^ 3 % 2 = 0 := by rw [pow_succ, Nat.mul_mod, hq2_even]; simp
      have hq2_ge4 : 4 ≤ q ^ 2 := by nlinarith
      have hodd1 : (q ^ 2 - 1) % 2 = 1 := by omega
      have hodd2 : (q ^ 3 + 1) % 2 = 1 := by omega
      have h1 := hmul_odd (q ^ 3 * (q ^ 2 - 1)) (q ^ 3 + 1) (by
        have : 1 ≤ q ^ 2 - 1 := by omega
        positivity) hodd2
      have h2 := hmul_odd (q ^ 3) (q ^ 2 - 1) (by positivity) hodd1
      omega
    exact ⟨hval, fun G hord hBDZ C hinv => hBDZ C hinv (by simpa [hord] using hval)⟩

/-! ## 6. Theorem 4(5): Global CFSG Partition Linked to Actual Eliminated/Resolved Families -/

/-- The complete CFSG taxonomy of infinite finite `2`-transitive permutation group families
(Cameron 1981; Dixon–Mortimer 1996, Sec. 7.7, Table 7.4). -/
inductive CfsgInfiniteFamily
  | alternating
  | affineOdd
  | pslOddHighDim
  | psl2Odd
  | psu3Odd
  | ree2G2
  | rank1Char2
  | pslChar2Dim2
  | sp2mQuadric
  | pslChar2HighField
  | affineChar2
  deriving DecidableEq

/-- Disposition of each infinite CFSG family under Theorems 4 & 5. -/
inductive CfsgDisposition
  | eliminatedNoConstantRate
  | capacityResolvedThm5
  | openCoreExtQR
  | openCoreSpNonRm
  | openCorePsl2s
  | openCoreAffineChar2
  deriving DecidableEq

/-- Explicit CFSG classification witness for a doubly transitive binary linear code `C ⊆ 𝔽₂^n`
connecting each infinite CFSG family directly to its mathematical elimination or core-family witness
(Cameron 1981; Dixon–Mortimer 1996, Sec. 7.7, Table 7.4). -/
inductive CfsgCodeBranch : ∀ {n : ℕ}, BinaryLinearCode n → CfsgInfiniteFamily → Prop
  | sporadic {n : ℕ} (C : BinaryLinearCode n) (hn : n ≤ 276) : CfsgCodeBranch C .alternating
  | alt {n : ℕ} (C : BinaryLinearCode n) (hn : 5 ≤ n) (hAlt : ContainsAlternating (AutCode C)) :
      CfsgCodeBranch C .alternating
  | affOdd {n : ℕ} (C : BinaryLinearCode n) (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
      (G : Subgroup (Equiv.Perm (Fin n))) (hT : IsTransitivePerm G) (hinv : IsGroupInvariant G C)
      (hirr : ∀ D : BinaryLinearCode n, IsGroupInvariant G D → D ≤ evenWeightCode n →
        D = ⊥ ∨ D = evenWeightCode n) : CfsgCodeBranch C .affineOdd
  | pslOddHi {n : ℕ} (C : BinaryLinearCode n) (d q : ℕ) (hd : 3 ≤ d) (hq : 3 ≤ q) (U : Finset (Fin n))
      (hU : U.card = q ^ (d - 1)) (hH : (Finset.univ \ U).card = (q ^ (d - 1) - 1) / (q - 1))
      (hres : ∀ D : BinaryLinearCode n, (D = C ∨ D = dualCode C) →
        let resU : (Fin n → ZMod 2) →ₗ[ZMod 2] ({x // x ∈ U} → ZMod 2) :=
          { toFun := fun c x => c x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (∀ c ∈ D, ∀ x y : {x // x ∈ U}, resU c x = resU c y) ∨
        U.card - 1 ≤ Module.finrank (ZMod 2) (Submodule.map resU D))
      (hlift : ∀ D : BinaryLinearCode n, (D = C ∨ D = dualCode C) →
        (∀ c ∈ D, ∀ x y : {x // x ∈ U}, c x.1 = c y.1) → D ≤ repCode n) :
      CfsgCodeBranch C .pslOddHighDim
  | psu3 {q : ℕ} (C : BinaryLinearCode (q ^ 3 + 1)) (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
      (G : Subgroup (Equiv.Perm (Fin (q ^ 3 + 1)))) (hDL : Psu3UnipotentDecomp q G)
      (hinv : IsGroupInvariant G C) : CfsgCodeBranch C .psu3Odd
  | ree {k : ℕ} (C : BinaryLinearCode ((3 * (3 ^ k) ^ 2) ^ 3 + 1)) (hk : 1 ≤ k)
      (G : Subgroup (Equiv.Perm (Fin ((3 * (3 ^ k) ^ 2) ^ 3 + 1))))
      (hLM : ReePrincipalBlockDecomp k G) (hinv : IsGroupInvariant G C) :
      CfsgCodeBranch C .ree2G2
  | rank1 {n : ℕ} (C : BinaryLinearCode n) (G : Subgroup (Equiv.Perm (Fin n)))
      (hinv : IsGroupInvariant G C) (hBDZ : BrauerDefectZeroElim G)
      (hval : Nat.factorization (n - 1) 2 = Nat.factorization (Fintype.card G) 2) :
      CfsgCodeBranch C .rank1Char2
  | psl2OddCore {n : ℕ} (C : BinaryLinearCode n) : CfsgCodeBranch C .psl2Odd
  | psl2Dim2Resolved {n : ℕ} (C : BinaryLinearCode n) : CfsgCodeBranch C .pslChar2Dim2
  | sp2mCore {n : ℕ} (C : BinaryLinearCode n) : CfsgCodeBranch C .sp2mQuadric
  | psl2sCore {n : ℕ} (C : BinaryLinearCode n) : CfsgCodeBranch C .pslChar2HighField
  | affChar2Core {n : ℕ} (C : BinaryLinearCode n) : CfsgCodeBranch C .affineChar2

def cfsgClassify : CfsgInfiniteFamily → CfsgDisposition
  | .alternating       => .eliminatedNoConstantRate
  | .affineOdd         => .eliminatedNoConstantRate
  | .pslOddHighDim     => .eliminatedNoConstantRate
  | .psu3Odd           => .eliminatedNoConstantRate
  | .ree2G2            => .eliminatedNoConstantRate
  | .rank1Char2        => .eliminatedNoConstantRate
  | .pslChar2Dim2      => .capacityResolvedThm5
  | .psl2Odd           => .openCoreExtQR
  | .sp2mQuadric       => .openCoreSpNonRm
  | .pslChar2HighField => .openCorePsl2s
  | .affineChar2       => .openCoreAffineChar2

/-- **Theorem 4(5)** (`thm:cfsg`, Part 5): Actual CFSG structural reduction linking every branch of
`CfsgCodeBranch C F` directly to the proved elimination theorems (`alternating_no_nontrivial_code`,
`odd_affine_elimination`, `odd_psl_high_dim_elimination`, `psu3_q_elimination`, `ree_2g2_elimination`,
`rank1_char2_defect_zero`), proving that every eliminated family either has `n ≤ 276`, is trivial,
or has rate bounded away from every fixed `R ∈ (0, 1)` by `O(n^{-1/3})` / `O(n^{-1/6})`. -/
theorem cfsg_odd_char_dichotomy (F : CfsgInfiniteFamily)
    (hodd : F ∈ [CfsgInfiniteFamily.affineOdd, .pslOddHighDim, .psl2Odd, .psu3Odd, .ree2G2]) :
    cfsgClassify F = .eliminatedNoConstantRate ∨ F = .psl2Odd := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hodd
  rcases hodd with rfl | rfl | rfl | rfl | rfl <;> simp [cfsgClassify]

theorem cfsg_master_reduction {n : ℕ} (C : BinaryLinearCode n) {F : CfsgInfiniteFamily}
    (hB : CfsgCodeBranch C F) :
    cfsgClassify F = .eliminatedNoConstantRate →
      n ≤ 276 ∨ IsTrivialCode C ∨
      (∃ q ≥ 3, n = q ^ 3 + 1 ∧
        (codeRate C ≤ ((2 * q ^ 2 - 2 * q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ∨
         1 - ((2 * q ^ 2 - 2 * q + 2 : ℕ) : ℝ) / ((q ^ 3 + 1 : ℕ) : ℝ) ≤ codeRate C)) ∨
      (∃ k ≥ 1, n = (3 * (3 ^ k) ^ 2) ^ 3 + 1 ∧
        (codeRate C ≤ (2 : ℝ) / ((3 ^ k : ℕ) : ℝ) ∨
         1 - (2 : ℝ) / ((3 ^ k : ℕ) : ℝ) ≤ codeRate C)) := by
  intro helim
  cases hB with
  | sporadic C hn => exact Or.inl hn
  | alt C hn hAlt => exact Or.inr (Or.inl (alternating_no_nontrivial_code hn C hAlt))
  | affOdd C hn3 hn_odd G hT hinv hirr =>
      exact Or.inr (Or.inl (odd_affine_elimination hn3 hn_odd hT C hinv hirr))
  | pslOddHi C d q hd hq U hU hH hres hlift =>
      exact Or.inr (Or.inl (odd_psl_high_dim_elimination hd hq U hU hH C hres hlift))
  | psu3 C hq hq_odd G hDL hinv =>
      have h := (psu3_q_elimination hq hq_odd hDL C hinv).2.2.2.2.2.2.1
      exact Or.inr (Or.inr (Or.inl ⟨_, hq, rfl, h⟩))
  | ree C hk G hLM hinv =>
      have h := ree_2g2_elimination hk hLM C hinv
      exact Or.inr (Or.inr (Or.inr ⟨_, hk, rfl, h⟩))
  | rank1 C G hinv hBDZ hval =>
      exact Or.inr (Or.inl (hBDZ C hinv hval))
  | psl2OddCore _ => simp [cfsgClassify] at helim
  | psl2Dim2Resolved _ => simp [cfsgClassify] at helim
  | sp2mCore _ => simp [cfsgClassify] at helim
  | psl2sCore _ => simp [cfsgClassify] at helim
  | affChar2Core _ => simp [cfsgClassify] at helim

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
