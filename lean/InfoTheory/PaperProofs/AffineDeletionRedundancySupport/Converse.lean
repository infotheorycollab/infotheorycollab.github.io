import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Defs
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.ConverseArith
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.Sort

/-!
# Interval-Rank Lemma (Lemma 1) and Finite-Length Converse (Theorem 1)

Formalizes Section III of *Sharp Redundancy of Binary Affine Deletion Codes*:
- `interval_length_le_add_rank` (Lemma 1): If `C = u + V` corrects `t` deletions and an interval
  `J` of length `ℓ` supports `c < s = 2t - 1` checks in `V⊥`, then `ℓ ≤ c + R`.
- `affine_deletion_converse` (Theorem 1): For all `1 ≤ t ≤ n`,
  `⌈2 √(s (n + s + 1))⌉ - 3 s ≤ A_t(n)` where `s = 2t - 1`.
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (h rfl)
  · rfl

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

theorem zmod2_add_sub_cancel (x y : ZMod 2) : x + (x - y) = y := by
  fin_cases x <;> fin_cases y <;> rfl

/-! ### 1. Interval restrictions, zero extensions, and duality dimensions -/

def intervalEmbed {n : ℕ} (a ℓ : ℕ) (ha : a + ℓ ≤ n) : Fin ℓ ↪ Fin n where
  toFun j := ⟨a + j.1, by omega⟩
  inj' := fun i j hij => by
    ext
    have h := congrArg Fin.val hij
    dsimp at h
    omega

@[simp]
theorem intervalEmbed_val {n a ℓ : ℕ} (ha : a + ℓ ≤ n) (j : Fin ℓ) :
    (intervalEmbed a ℓ ha j).1 = a + j.1 := rfl

def intervalSet {n : ℕ} (a ℓ : ℕ) (ha : a + ℓ ≤ n) : Finset (Fin n) :=
  Finset.univ.map (intervalEmbed a ℓ ha)

theorem mem_intervalSet_iff {n a ℓ : ℕ} (ha : a + ℓ ≤ n) (i : Fin n) :
    i ∈ intervalSet a ℓ ha ↔ a ≤ i.1 ∧ i.1 < a + ℓ := by
  simp only [intervalSet, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    rw [intervalEmbed_val]
    exact ⟨Nat.le_add_right a j.1, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨i.1 - a, by omega⟩, ?_⟩
    apply Fin.ext
    change a + (i.1 - a) = i.1
    omega

def restrictInterval {n : ℕ} (a ℓ : ℕ) (ha : a + ℓ ≤ n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) where
  toFun x j := x (intervalEmbed a ℓ ha j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroExtendInterval {n : ℕ} (a ℓ : ℕ) (_ha : a + ℓ ≤ n) :
    (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w i := if h : a ≤ i.1 ∧ i.1 < a + ℓ then w ⟨i.1 - a, by omega⟩ else 0
  map_add' w₁ w₂ := by
    ext i
    by_cases h : a ≤ i.1 ∧ i.1 < a + ℓ <;> simp [h]
  map_smul' c w := by
    ext i
    by_cases h : a ≤ i.1 ∧ i.1 < a + ℓ <;> simp [h]

theorem restrictInterval_zeroExtendInterval {n a ℓ : ℕ} (ha : a + ℓ ≤ n) (w : Fin ℓ → ZMod 2) :
    restrictInterval a ℓ ha (zeroExtendInterval a ℓ ha w) = w := by
  ext j
  change (if h : a ≤ a + j.1 ∧ a + j.1 < a + ℓ
    then w ⟨(a + j.1) - a, by omega⟩ else 0) = w j
  have h : a ≤ a + j.1 ∧ a + j.1 < a + ℓ := ⟨Nat.le_add_right a j.1, by omega⟩
  rw [dite_cond_eq_true (eq_true h)]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem zeroExtendInterval_outside {n a ℓ : ℕ} (ha : a + ℓ ≤ n) (w : Fin ℓ → ZMod 2)
    (i : Fin n) (hi : i ∉ intervalSet a ℓ ha) : zeroExtendInterval a ℓ ha w i = 0 := by
  rw [mem_intervalSet_iff] at hi
  simp [zeroExtendInterval, hi]

theorem zeroExtendInterval_injective {n a ℓ : ℕ} (ha : a + ℓ ≤ n) :
    Function.Injective (zeroExtendInterval a ℓ ha) := by
  intro w₁ w₂ h
  have := congrArg (restrictInterval a ℓ ha) h
  simpa [restrictInterval_zeroExtendInterval] using this

theorem zeroExtendInterval_restrictInterval {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (h : Fin n → ZMod 2) (hsupp : ∀ i, i ∉ intervalSet a ℓ ha → h i = 0) :
    zeroExtendInterval a ℓ ha (restrictInterval a ℓ ha h) = h := by
  ext i
  by_cases hi : a ≤ i.1 ∧ i.1 < a + ℓ
  · change (if h' : a ≤ i.1 ∧ i.1 < a + ℓ then
      h (intervalEmbed a ℓ ha ⟨i.1 - a, by omega⟩) else 0) = h i
    rw [dite_cond_eq_true (eq_true hi)]
    congr 1
    apply Fin.ext
    change a + (i.1 - a) = i.1
    omega
  · change (if h' : a ≤ i.1 ∧ i.1 < a + ℓ then
      h (intervalEmbed a ℓ ha ⟨i.1 - a, by omega⟩) else 0) = h i
    rw [dite_cond_eq_false (eq_false hi)]
    exact (hsupp i (by rwa [mem_intervalSet_iff])).symm

theorem dot2_zeroExtendInterval {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (w : Fin ℓ → ZMod 2) (x : Fin n → ZMod 2) :
    dot2 (zeroExtendInterval a ℓ ha w) x = dot2 w (restrictInterval a ℓ ha x) := by
  unfold dot2
  rw [← Finset.sum_subset (Finset.subset_univ (intervalSet a ℓ ha))]
  · rw [intervalSet, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : zeroExtendInterval a ℓ ha w (intervalEmbed a ℓ ha j) = w j :=
      congrFun (restrictInterval_zeroExtendInterval ha w) j
    rw [hj]
    rfl
  · intro i _ hi
    rw [zeroExtendInterval_outside ha w i hi, zero_mul]

/-- Local supported-check space on `J` is linearly equivalent to the dual of the projection `V|_J`. -/
def supportedChecksEquivDualProj {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    supportedChecks (dualSpace V) (intervalSet a ℓ ha) ≃ₗ[ZMod 2]
      dualSpace (V.map (restrictInterval a ℓ ha)) where
  toFun h := ⟨restrictInterval a ℓ ha h.1, by
    rintro _ ⟨v, hv, rfl⟩
    rw [← dot2_zeroExtendInterval ha, zeroExtendInterval_restrictInterval ha h.1 h.2.2]
    exact h.2.1 v hv⟩
  invFun w := ⟨zeroExtendInterval a ℓ ha w.1, ⟨by
    intro v hv
    rw [dot2_zeroExtendInterval ha]
    exact w.2 _ ⟨v, hv, rfl⟩,
    fun i hi => zeroExtendInterval_outside ha w.1 i hi⟩⟩
  left_inv h := Subtype.ext (zeroExtendInterval_restrictInterval ha h.1 h.2.2)
  right_inv w := Subtype.ext (restrictInterval_zeroExtendInterval ha w.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_proj_add_supported {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (V.map (restrictInterval a ℓ ha)) +
      Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (intervalSet a ℓ ha)) = ℓ := by
  rw [(supportedChecksEquivDualProj ha V).finrank_eq]
  exact finrank_add_finrank_dualSpace (V.map (restrictInterval a ℓ ha))

/-- Subspace `W ⊆ 𝔽₂^ℓ` of vectors whose zero extension to `Fin n` lies in `V`. -/
def localSupportedV {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (a ℓ : ℕ) (ha : a + ℓ ≤ n) : Submodule (ZMod 2) (Fin ℓ → ZMod 2) :=
  V.comap (zeroExtendInterval a ℓ ha)

theorem localSupportedV_eq_dual_restrict {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    localSupportedV V a ℓ ha = dualSpace ((dualSpace V).map (restrictInterval a ℓ ha)) := by
  ext w
  simp only [localSupportedV, Submodule.mem_comap]
  constructor
  · intro hw
    have hw' : zeroExtendInterval a ℓ ha w ∈ dualSpace (dualSpace V) := by
      rwa [dualSpace_dualSpace V]
    rintro _ ⟨h, hh, rfl⟩
    change dot2 w (restrictInterval a ℓ ha h) = 0
    rw [← dot2_zeroExtendInterval ha]
    exact hw' h hh
  · intro hw
    rw [← dualSpace_dualSpace V]
    intro h hh
    change dot2 (zeroExtendInterval a ℓ ha w) h = 0
    rw [dot2_zeroExtendInterval ha]
    exact hw _ ⟨h, hh, rfl⟩

theorem finrank_localSupportedV_add_restricted {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (localSupportedV V a ℓ ha) +
      Module.finrank (ZMod 2) ((dualSpace V).map (restrictInterval a ℓ ha)) = ℓ := by
  rw [localSupportedV_eq_dual_restrict ha V, add_comm]
  exact finrank_add_finrank_dualSpace ((dualSpace V).map (restrictInterval a ℓ ha))

/-! ### 2. Consecutive-difference (derivative) map and prefix-indicator basis -/

def derivMap (m : ℕ) : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun z j := z j.castSucc + z j.succ
  map_add' x y := by ext j; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem derivMap_surjective (m : ℕ) : Function.Surjective (derivMap m) := by
  intro v
  refine ⟨fun i => ∑ k : Fin m, if k.1 < i.1 then v k else 0, ?_⟩
  ext j
  change (∑ k : Fin m, if k.1 < j.1 then v k else 0) +
    (∑ k : Fin m, if k.1 < j.1 + 1 then v k else 0) = v j
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin m,
      (if k.1 < j.1 then v k else 0) + (if k.1 < j.1 + 1 then v k else 0) =
      if k = j then v j else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
      by_cases hlt : k.1 < j.1
      · have hlt2 : k.1 < j.1 + 1 := by omega
        simp only [hlt, hlt2, hkj, ↓reduceIte]
        exact zmod2_add_self (v k)
      · have hlt2 : ¬ k.1 < j.1 + 1 := by omega
        simp [hlt, hlt2, hkj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem finrank_ker_derivMap_le_one (m : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (derivMap m)) ≤ 1 := by
  let ev0 : LinearMap.ker (derivMap m) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => z.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev0 := by
    intro x y hxy
    apply Subtype.ext
    ext ⟨i, hi⟩
    induction i with
    | zero => exact hxy
    | succ k ih =>
      have hk : k < m := by omega
      have hx : x.1 ⟨k, by omega⟩ + x.1 ⟨k + 1, hi⟩ = 0 := congrFun x.2 ⟨k, hk⟩
      have hy : y.1 ⟨k, by omega⟩ + y.1 ⟨k + 1, hi⟩ = 0 := congrFun y.2 ⟨k, hk⟩
      have heq : x.1 ⟨k, by omega⟩ = y.1 ⟨k, by omega⟩ := ih (by omega)
      rw [← zmod2_eq_of_add_eq_zero hx, ← zmod2_eq_of_add_eq_zero hy, heq]
  calc Module.finrank (ZMod 2) (LinearMap.ker (derivMap m))
      ≤ Module.finrank (ZMod 2) (ZMod 2) := ev0.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self (ZMod 2)

/-- Nonempty prefix indicator vector `e_k(j) = 1` iff `j ≤ k`. -/
def prefixVec (m : ℕ) (k : Fin m) : Fin m → ZMod 2 :=
  fun j => if j ≤ k then 1 else 0

theorem pi_single_eq_prefixVec {m : ℕ} (k : Fin m) :
    Pi.single k (1 : ZMod 2) =
      prefixVec m k + if h : 0 < k.1 then prefixVec m ⟨k.1 - 1, by omega⟩ else 0 := by
  ext j
  by_cases hk0 : 0 < k.1
  · simp only [Pi.single_apply, Pi.add_apply, dite_cond_eq_true (eq_true hk0), prefixVec]
    by_cases hjk : j = k
    · subst hjk
      have hnot : ¬ (j ≤ (⟨j.1 - 1, by omega⟩ : Fin m)) := by
        change ¬ (j.1 ≤ j.1 - 1); omega
      simp [hnot]
    · by_cases hlt : j.1 < k.1
      · have h1 : j ≤ k := Nat.le_of_lt hlt
        have h2 : j ≤ (⟨k.1 - 1, by omega⟩ : Fin m) := by
          change j.1 ≤ k.1 - 1; omega
        simp [hjk, h1, h2, zmod2_add_self]
      · have h1 : ¬ (j ≤ k) := by
          change ¬ (j.1 ≤ k.1)
          have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          omega
        have h2 : ¬ (j ≤ (⟨k.1 - 1, by omega⟩ : Fin m)) := by
          change ¬ (j.1 ≤ k.1 - 1); omega
        simp [hjk, h1, h2]
  · simp only [Pi.single_apply, Pi.add_apply, dite_cond_eq_false (eq_false hk0),
      Pi.zero_apply, add_zero, prefixVec]
    have hk_eq : k.1 = 0 := by omega
    by_cases hjk : j = k
    · subst hjk; simp
    · have hnot : ¬ (j ≤ k) := by
        change ¬ (j.1 ≤ k.1)
        have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        omega
      simp [hjk, hnot]

theorem exists_prefixVec_sum {m : ℕ} (w : Fin m → ZMod 2) :
    ∃ S : Finset (Fin m), w = ∑ k ∈ S, prefixVec m k := by
  have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ZMod 2) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hmem : w ∈ Submodule.span (ZMod 2) (Set.range (prefixVec m)) := by
    rw [hw]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [pi_single_eq_prefixVec j]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) ?_
    split_ifs with h
    · exact Submodule.subset_span ⟨⟨j.1 - 1, by omega⟩, rfl⟩
    · exact Submodule.zero_mem _
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  refine ⟨Finset.univ.filter (fun k => c k ≠ 0), ?_⟩
  rw [← hc]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun k => c k ≠ 0) Finset.univ)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hck : c k ≠ 0 := (Finset.mem_filter.mp hk).2
    rw [zmod2_eq_one_of_ne_zero hck, one_smul]
  · intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    rw [hk, zero_smul]

/-- Minimal subset of prefix indicators realizing the coset `w + U` has size at most `codim U`. -/
theorem exists_small_prefix_subset {m : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    (w : Fin m → ZMod 2) :
    ∃ S : Finset (Fin m), w - ∑ k ∈ S, prefixVec m k ∈ U ∧
      S.card ≤ Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) := by
  classical
  have hex : ∃ d : ℕ, ∃ S : Finset (Fin m), S.card = d ∧ w - ∑ k ∈ S, prefixVec m k ∈ U := by
    rcases exists_prefixVec_sum w with ⟨S, hS⟩
    exact ⟨S.card, S, rfl, by rw [hS, sub_self]; exact U.zero_mem⟩
  let d₀ := Nat.find hex
  obtain ⟨S, hScard, hSmem⟩ := Nat.find_spec hex
  refine ⟨S, hSmem, ?_⟩
  have hli : LinearIndependent (ZMod 2) (fun j : S => U.mkQ (prefixVec m j.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let T : Finset S := Finset.univ.filter (fun j => c j ≠ 0)
    by_contra hne
    push Not at hne
    rcases hne with ⟨j₀, hj₀⟩
    have hTne : T.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hsumT : ∑ j ∈ T, U.mkQ (prefixVec m j.1) = 0 := by
      rw [← hc]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : S => c j ≠ 0) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
        rw [zmod2_eq_one_of_ne_zero hcj, one_smul]
      · intro j _ hj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj, zero_smul]
    have hT_in_U : ∑ j ∈ T, prefixVec m j.1 ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      exact hsumT
    let T' : Finset (Fin m) := T.image Subtype.val
    have hT'sub : T' ⊆ S := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      exact j.2
    have hT'ne : T'.Nonempty := hTne.image _
    let S' : Finset (Fin m) := S \ T'
    have hS'lt : S'.card < d₀ := by
      have hcard_sdiff : S'.card = S.card - T'.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'sub]
      have hpos : 0 < T'.card := hT'ne.card_pos
      have hle : T'.card ≤ S.card := Finset.card_le_card hT'sub
      omega
    have hsumT' : ∑ k ∈ T', prefixVec m k = ∑ j ∈ T, prefixVec m j.1 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    have hsum_split : ∑ k ∈ S, prefixVec m k =
        (∑ k ∈ S', prefixVec m k) + ∑ k ∈ T', prefixVec m k := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hT'sub]
    have hS'mem : w - ∑ k ∈ S', prefixVec m k ∈ U := by
      have hEq : w - ∑ k ∈ S', prefixVec m k =
          (w - ∑ k ∈ S, prefixVec m k) + ∑ k ∈ T', prefixVec m k := by
        rw [hsum_split]; abel
      rw [hEq, hsumT']
      exact U.add_mem hSmem hT_in_U
    exact Nat.find_min hex hS'lt ⟨S', rfl, hS'mem⟩
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hcard

/-! ### 3. Counting runs of ones in prefix sums -/

def runStarts {m : ℕ} (v : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun j => v j = 1 ∧ ∀ h : 0 < j.1, v ⟨j.1 - 1, by omega⟩ = 0)

def runEnds {m : ℕ} (v : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun j => v j = 1 ∧ ∀ h : j.1 + 1 < m, v ⟨j.1 + 1, h⟩ = 0)

theorem card_runStarts_eq_card_runEnds {m : ℕ} : ∀ (v : Fin m → ZMod 2),
    (runStarts v).card = (runEnds v).card := by
  induction m with
  | zero => intro v; simp [runStarts, runEnds]
  | succ m ih_m =>
    intro v
    let v' : Fin m → ZMod 2 := fun j => v j.castSucc
    have ih := ih_m v'
    by_cases hlast : v (Fin.last m) = 0
    · have hS : runStarts v = (runStarts v').map Fin.castSuccEmb := by
        ext j
        simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨hvj, hprev⟩
          have hne : j ≠ Fin.last m := fun h => by rw [h, hlast] at hvj; exact absurd hvj (by decide)
          have hlt : j.1 < m := by
            have := j.2; have : j.1 ≠ m := fun h => hne (Fin.ext h); omega
          refine ⟨⟨j.1, hlt⟩, ⟨hvj, fun h0 => hprev h0⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨hvk, hprev⟩, rfl⟩
          exact ⟨hvk, fun h0 => hprev h0⟩
      have hE : runEnds v = (runEnds v').map Fin.castSuccEmb := by
        ext j
        simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨hvj, hnext⟩
          have hne : j ≠ Fin.last m := fun h => by rw [h, hlast] at hvj; exact absurd hvj (by decide)
          have hlt : j.1 < m := by
            have := j.2; have : j.1 ≠ m := fun h => hne (Fin.ext h); omega
          refine ⟨⟨j.1, hlt⟩, ⟨hvj, fun h1 => hnext (by omega)⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨hvk, hnext⟩, rfl⟩
          refine ⟨hvk, fun h1 => ?_⟩
          by_cases hkm : k.1 + 1 < m
          · exact hnext hkm
          · have : (⟨k.castSucc.1 + 1, h1⟩ : Fin (m + 1)) = Fin.last m := by
              apply Fin.ext; simp; omega
            rw [this, hlast]
      rw [hS, hE, Finset.card_map, Finset.card_map, ih]
    · have hlast1 : v (Fin.last m) = 1 := zmod2_eq_one_of_ne_zero hlast
      cases m with
      | zero =>
        have hS : runStarts v = {0} := by
          ext j; fin_cases j
          simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => rfl, fun _ => ⟨hlast1, fun h0 => by omega⟩⟩
        have hE : runEnds v = {0} := by
          ext j; fin_cases j
          simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => rfl, fun _ => ⟨hlast1, fun h1 => by omega⟩⟩
        rw [hS, hE]
      | succ k =>
        by_cases hprev0 : v (Fin.last k).castSucc = 0
        · have hS : runStarts v = insert (Fin.last (k + 1)) ((runStarts v').map Fin.castSuccEmb) := by
            ext j
            simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨hvj, hprev⟩
              by_cases hj : j = Fin.last (k + 1)
              · exact Or.inl hj
              · have hlt : j.1 < k + 1 := by
                  have := j.2; have : j.1 ≠ k + 1 := fun h => hj (Fin.ext h); omega
                exact Or.inr ⟨⟨j.1, hlt⟩, ⟨hvj, fun h0 => hprev h0⟩, Fin.ext rfl⟩
            · rintro (rfl | ⟨r, ⟨hvr, hprev⟩, rfl⟩)
              · refine ⟨hlast1, fun _ => ?_⟩
                have heq_idx : (⟨(Fin.last (k + 1)).1 - 1, by omega⟩ : Fin (k + 2)) =
                    (Fin.last k).castSucc := by apply Fin.ext; simp
                rw [heq_idx]; exact hprev0
              · exact ⟨hvr, fun h0 => hprev h0⟩
          have hE : runEnds v = insert (Fin.last (k + 1)) ((runEnds v').map Fin.castSuccEmb) := by
            ext j
            simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨hvj, hnext⟩
              by_cases hj : j = Fin.last (k + 1)
              · exact Or.inl hj
              · have hlt : j.1 < k + 1 := by
                  have := j.2; have : j.1 ≠ k + 1 := fun h => hj (Fin.ext h); omega
                exact Or.inr ⟨⟨j.1, hlt⟩, ⟨hvj, fun h1 => hnext (by omega)⟩, Fin.ext rfl⟩
            · rintro (rfl | ⟨r, ⟨hvr, hnext⟩, rfl⟩)
              · exact ⟨hlast1, fun h1 => by simp at h1⟩
              · refine ⟨hvr, fun h1 => ?_⟩
                by_cases hr : r.1 + 1 < k + 1
                · exact hnext hr
                · exfalso
                  have hr_eq : r = Fin.last k := by ext; simp; omega
                  rw [hr_eq] at hvr
                  have : v (Fin.last k).castSucc = 1 := hvr
                  rw [hprev0] at this; exact absurd this (by decide)
          have hnotS : Fin.last (k + 1) ∉ (runStarts v').map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          have hnotE : Fin.last (k + 1) ∉ (runEnds v').map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          rw [hS, hE, Finset.card_insert_of_notMem hnotS, Finset.card_insert_of_notMem hnotE,
            Finset.card_map, Finset.card_map, ih]
        · have hprev1 : v (Fin.last k).castSucc = 1 := zmod2_eq_one_of_ne_zero hprev0
          have hS : runStarts v = (runStarts v').map Fin.castSuccEmb := by
            ext j
            simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨hvj, hprev⟩
              have hj : j ≠ Fin.last (k + 1) := by
                intro h
                subst h
                have h0 := hprev (by simp : 0 < (Fin.last (k + 1)).1)
                have : (⟨(Fin.last (k + 1)).1 - 1, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := by
                  ext; simp
                rw [this, hprev1] at h0
                exact absurd h0 (by decide)
              have hlt : j.1 < k + 1 := by
                have := j.2; have : j.1 ≠ k + 1 := fun h => hj (Fin.ext h); omega
              exact ⟨⟨j.1, hlt⟩, ⟨hvj, fun h0 => hprev h0⟩, Fin.ext rfl⟩
            · rintro ⟨r, ⟨hvr, hprev⟩, rfl⟩
              exact ⟨hvr, fun h0 => hprev h0⟩
          have hmemE : (Fin.last k) ∈ runEnds v' := by
            simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hprev1, fun h1 => by simp at h1⟩
          have hE : runEnds v = insert (Fin.last (k + 1))
              (((runEnds v').erase (Fin.last k)).map Fin.castSuccEmb) := by
            ext j
            simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨hvj, hnext⟩
              by_cases hj : j = Fin.last (k + 1)
              · exact Or.inl hj
              · have hlt : j.1 < k + 1 := by
                  have := j.2; have : j.1 ≠ k + 1 := fun h => hj (Fin.ext h); omega
                have hne_k : (⟨j.1, hlt⟩ : Fin (k + 1)) ≠ Fin.last k := by
                  intro h
                  have hj_k : j.1 = k := congrArg Fin.val h
                  have h1 := hnext (by omega : j.1 + 1 < k + 2)
                  have : (⟨j.1 + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
                    ext; simp [hj_k]
                  rw [this, hlast1] at h1
                  exact absurd h1 (by decide)
                exact Or.inr ⟨⟨j.1, hlt⟩, ⟨hne_k, hvj, fun h1 => hnext (by omega)⟩, Fin.ext rfl⟩
            · rintro (rfl | ⟨r, ⟨hne_k, hvr, hnext⟩, rfl⟩)
              · exact ⟨hlast1, fun h1 => by simp at h1⟩
              · refine ⟨hvr, fun h1 => ?_⟩
                have hr : r.1 + 1 < k + 1 := by
                  have := r.2; have : r.1 ≠ k := fun h => hne_k (Fin.ext h); omega
                exact hnext hr
          have hnotE : Fin.last (k + 1) ∉ ((runEnds v').erase (Fin.last k)).map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          rw [hS, hE, Finset.card_insert_of_notMem hnotE, Finset.card_map, Finset.card_map,
            Finset.card_erase_of_mem hmemE]
          have hpos : 0 < (runEnds v').card := Finset.card_pos.mpr ⟨_, hmemE⟩
          omega

theorem prefixSum_diff_adj {m : ℕ} (S : Finset (Fin m)) (j : Fin m) (hj : j.1 + 1 < m) :
    (∑ k ∈ S, prefixVec m k) j + (∑ k ∈ S, prefixVec m k) ⟨j.1 + 1, hj⟩ =
      if j ∈ S then 1 else 0 := by
  simp only [Finset.sum_apply, ← Finset.sum_add_distrib, prefixVec]
  have hterm : ∀ k : Fin m,
      ((if j ≤ k then (1 : ZMod 2) else 0) +
       (if (⟨j.1 + 1, hj⟩ : Fin m) ≤ k then (1 : ZMod 2) else 0)) =
      if k = j then 1 else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      have hnot : ¬ ((⟨k.1 + 1, hj⟩ : Fin m) ≤ k) := by
        change ¬ (k.1 + 1 ≤ k.1); omega
      simp [hnot]
    · by_cases hjk : j ≤ k
      · have hlt : j.1 < k.1 := lt_of_le_of_ne hjk (fun h => hkj (Fin.ext h.symm))
        have h2 : (⟨j.1 + 1, hj⟩ : Fin m) ≤ k := by change j.1 + 1 ≤ k.1; omega
        simp [hjk, h2, hkj, zmod2_add_self]
      · have h2 : ¬ ((⟨j.1 + 1, hj⟩ : Fin m) ≤ k) := by
          change ¬ (j.1 + 1 ≤ k.1)
          have : ¬ (j.1 ≤ k.1) := hjk
          omega
        simp [hjk, h2, hkj]
  simp [hterm]

theorem prefixSum_last {m : ℕ} (S : Finset (Fin m)) (j : Fin m) (hj : j.1 + 1 = m) :
    (∑ k ∈ S, prefixVec m k) j = if j ∈ S then 1 else 0 := by
  simp only [Finset.sum_apply, prefixVec]
  have hterm : ∀ k : Fin m, (if j ≤ k then (1 : ZMod 2) else 0) = if k = j then 1 else 0 := by
    intro k
    have hiff : j ≤ k ↔ k = j := by
      constructor
      · intro h; ext; have := k.2; change j.1 ≤ k.1 at h; omega
      · rintro rfl; exact le_rfl
    simp [hiff]
  simp [hterm]

theorem two_mul_card_runEnds_le {m : ℕ} (S : Finset (Fin m)) :
    2 * (runEnds (∑ k ∈ S, prefixVec m k)).card ≤ S.card + 1 := by
  classical
  set v : Fin m → ZMod 2 := ∑ k ∈ S, prefixVec m k
  have hEndsSub : runEnds v ⊆ S := by
    intro j hj
    simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hlt : j.1 + 1 < m
    · have hadj := prefixSum_diff_adj S j hlt
      change v j + v ⟨j.1 + 1, hlt⟩ = if j ∈ S then 1 else 0 at hadj
      rw [hj.1, hj.2 hlt, add_zero] at hadj
      by_contra hnot
      rw [if_neg hnot] at hadj
      exact absurd hadj (by decide)
    · have heq : j.1 + 1 = m := by have := j.2; omega
      have hlast := prefixSum_last S j heq
      change v j = if j ∈ S then 1 else 0 at hlast
      rw [hj.1] at hlast
      by_contra hnot
      rw [if_neg hnot] at hlast
      exact absurd hlast (by decide)
  let posStarts : Finset (Fin m) := (runStarts v).filter (fun j => 0 < j.1)
  let prevStarts : Finset (Fin m) :=
    posStarts.attach.image (fun j => ⟨j.1.1 - 1, by
      have := j.1.2; omega⟩)
  have hPrevSub : prevStarts ⊆ S := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
    simp only [posStarts, runStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : (j.1 - 1) + 1 < m := by have := j.2; omega
    have hadj := prefixSum_diff_adj S ⟨j.1 - 1, by omega⟩ hlt
    change v ⟨j.1 - 1, by omega⟩ + v ⟨j.1 - 1 + 1, hlt⟩ = _ at hadj
    have hv0 : v ⟨j.1 - 1, by omega⟩ = 0 := hj.1.2 hj.2
    have hjeq : (⟨j.1 - 1 + 1, hlt⟩ : Fin m) = j := by ext; dsimp; omega
    rw [hv0, hjeq, hj.1.1, zero_add] at hadj
    by_contra hnot
    rw [if_neg hnot] at hadj
    exact absurd hadj (by decide)
  have hDisj : Disjoint (runEnds v) prevStarts := by
    rw [Finset.disjoint_left]
    intro i hiE hiP
    have hvi1 : v i = 1 := (Finset.mem_filter.mp hiE).2.1
    rcases Finset.mem_image.mp hiP with ⟨⟨j, hj⟩, _, rfl⟩
    simp only [posStarts, runStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hvi0 : v ⟨j.1 - 1, by omega⟩ = 0 := hj.1.2 hj.2
    rw [hvi0] at hvi1
    exact absurd hvi1 (by decide)
  have hPrevCard : prevStarts.card = posStarts.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have ha0 : 0 < a.1 := (Finset.mem_filter.mp ha).2
      have hb0 : 0 < b.1 := (Finset.mem_filter.mp hb).2
      have hval : a.1 - 1 = b.1 - 1 := Fin.mk.inj hab
      apply Subtype.ext
      apply Fin.ext
      change a.1 = b.1
      omega
  have hPosCard : (runStarts v).card ≤ posStarts.card + 1 := by
    cases m with
    | zero => simp [runStarts, posStarts]
    | succ k =>
      have hsub : runStarts v ⊆ insert (0 : Fin (k + 1)) posStarts := by
        intro j hj
        by_cases hj0 : 0 < j.1
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hj0⟩)
        · have : j = 0 := Fin.ext (by change j.1 = 0; omega)
          rw [this]; exact Finset.mem_insert_self _ _
      calc (runStarts v).card
          ≤ (insert (0 : Fin (k + 1)) posStarts).card := Finset.card_le_card hsub
        _ ≤ posStarts.card + 1 := Finset.card_insert_le _ _
  have hUnionCard : (runEnds v).card + prevStarts.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_card (Finset.union_subset hEndsSub hPrevSub)
  have hSE := card_runStarts_eq_card_runEnds v
  omega

/-! ### 4. Constructing the `m - h` strictly displaced self-alignment pairs -/

theorem exists_self_aligning_pairs {m : ℕ} (z : Fin (m + 1) → ZMod 2) :
    let h := (runEnds (derivMap m z)).card
    h ≤ m ∧ ∃ (f g : Fin (m - h) → Fin (m + 1)),
      StrictMono f ∧ StrictMono g ∧
      (∀ r, g r < f r) ∧ (∀ r, z (f r) = z (g r)) := by
  classical
  set v := derivMap m z
  set h := (runEnds v).card
  have hle : h ≤ m := by
    calc h ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  refine ⟨hle, ?_⟩
  let D_R : Finset (Fin (m + 1)) := insert (Fin.last m) ((runEnds v).map Fin.castSuccEmb)
  let K_R : Finset (Fin (m + 1)) := Finset.univ \ D_R
  have hD_R_card : D_R.card = h + 1 := by
    have hnot : Fin.last m ∉ (runEnds v).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  have hK_R_card : K_R.card = m - h := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hD_R_card]
    omega
  let gEmb : Fin (m - h) ↪o Fin (m + 1) := K_R.orderEmbOfFin hK_R_card
  let g : Fin (m - h) → Fin (m + 1) := fun r => gEmb r
  have hg_mem : ∀ r, g r ∈ K_R := fun r => K_R.orderEmbOfFin_mem hK_R_card r
  have hg_lt_m : ∀ r, (g r).1 < m := by
    intro r
    have hnot : g r ∉ D_R := (Finset.mem_sdiff.mp (hg_mem r)).2
    have hne : g r ≠ Fin.last m := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
    have := (g r).2
    have : (g r).1 ≠ m := fun h => hne (Fin.ext h)
    omega
  have hg_not_end : ∀ r, (⟨(g r).1, hg_lt_m r⟩ : Fin m) ∉ runEnds v := by
    intro r hmem
    have hnot : g r ∉ D_R := (Finset.mem_sdiff.mp (hg_mem r)).2
    apply hnot
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_map]
    exact ⟨⟨(g r).1, hg_lt_m r⟩, hmem, Fin.ext rfl⟩
  have hf_bound : ∀ r, (if v ⟨(g r).1, hg_lt_m r⟩ = 0 then (g r).1 + 1 else (g r).1 + 2) < m + 1 := by
    intro r
    split_ifs with hv0
    · have := hg_lt_m r; omega
    · have hv1 : v ⟨(g r).1, hg_lt_m r⟩ = 1 := zmod2_eq_one_of_ne_zero hv0
      have hne := hg_not_end r
      simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, hv1, not_forall] at hne
      rcases hne with ⟨hlt, _⟩
      omega
  let f : Fin (m - h) → Fin (m + 1) := fun r =>
    ⟨if v ⟨(g r).1, hg_lt_m r⟩ = 0 then (g r).1 + 1 else (g r).1 + 2, hf_bound r⟩
  refine ⟨f, g, ?_, gEmb.strictMono, ?_, ?_⟩
  · intro r₁ r₂ hr
    have hglt : (g r₁).1 < (g r₂).1 := gEmb.strictMono hr
    show (f r₁).1 < (f r₂).1
    dsimp only [f]
    split_ifs with hv1 hv2 hv2'
    · omega
    · omega
    · have hv1' : v ⟨(g r₁).1, hg_lt_m r₁⟩ = 1 := zmod2_eq_one_of_ne_zero hv1
      have hne := hg_not_end r₁
      simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, hv1', not_forall] at hne
      rcases hne with ⟨hlt1, hv_next⟩
      have hneq : (g r₂).1 ≠ (g r₁).1 + 1 := by
        intro heq
        have : (⟨(g r₁).1 + 1, hlt1⟩ : Fin m) = ⟨(g r₂).1, hg_lt_m r₂⟩ := Fin.ext heq.symm
        rw [this] at hv_next
        exact hv_next hv2'
      omega
    · omega
  · intro r
    show (g r).1 < (f r).1
    dsimp only [f]
    split_ifs <;> omega
  · intro r
    dsimp only [f]
    split_ifs with hv0
    · have hd : z (g r) + z ⟨(g r).1 + 1, by have := hg_lt_m r; omega⟩ = 0 := hv0
      exact (zmod2_eq_of_add_eq_zero hd).symm
    · have hv1 : v ⟨(g r).1, hg_lt_m r⟩ = 1 := zmod2_eq_one_of_ne_zero hv0
      have hne := hg_not_end r
      simp only [runEnds, Finset.mem_filter, Finset.mem_univ, true_and, hv1, not_forall] at hne
      rcases hne with ⟨hlt1, hv_next⟩
      have hv_next1 : v ⟨(g r).1 + 1, hlt1⟩ = 1 := zmod2_eq_one_of_ne_zero hv_next
      have hd1 : z (g r) + z ⟨(g r).1 + 1, by omega⟩ = 1 := hv1
      have hd2 : z ⟨(g r).1 + 1, by omega⟩ + z ⟨(g r).1 + 2, by omega⟩ = 1 := hv_next1
      have hsum : z (g r) + z ⟨(g r).1 + 2, by omega⟩ = 0 := by
        have h12 : (z (g r) + z ⟨(g r).1 + 1, by omega⟩) +
            (z ⟨(g r).1 + 1, by omega⟩ + z ⟨(g r).1 + 2, by omega⟩) = 0 := by
          rw [hd1, hd2]; decide
        have h0 := zmod2_add_self (z ⟨(g r).1 + 1, by omega⟩)
        linear_combination h12 - h0
      exact (zmod2_eq_of_add_eq_zero hsum).symm

/-! ### 5. Lemma 1: Interval-Rank Bound -/

/-- Gluing a local common subsequence of length `k` inside `[a, a + ℓ)` with identity matching
outside `[a, a + ℓ)` yields a global common subsequence of length `(n - ℓ) + k`. -/
theorem glue_common_subseq {n a ℓ k : ℕ} (ha : a + ℓ ≤ n)
    {x y : Fin n → ZMod 2}
    (hout : ∀ i : Fin n, i ∉ intervalSet a ℓ ha → x i = y i)
    (f g : Fin k → Fin ℓ) (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ r, x (intervalEmbed a ℓ ha (f r)) = y (intervalEmbed a ℓ ha (g r))) :
    HasCommonSubseq x y ((n - ℓ) + k) := by
  have hlen : a + k + (n - (a + ℓ)) = (n - ℓ) + k := by omega
  let buildMap : (Fin k → Fin ℓ) → Fin (a + k + (n - (a + ℓ))) → Fin n := fun h i =>
    if h1 : i.1 < a then ⟨i.1, by omega⟩
    else if h2 : i.1 < a + k then intervalEmbed a ℓ ha (h ⟨i.1 - a, by omega⟩)
    else ⟨i.1 - k + ℓ, by omega⟩
  have hMono : ∀ h : Fin k → Fin ℓ, StrictMono h → StrictMono (buildMap h) := by
    intro h hh i j hij
    have hij' : i.1 < j.1 := hij
    show (buildMap h i).1 < (buildMap h j).1
    by_cases h1i : i.1 < a
    · have hi_eq : (buildMap h i).1 = i.1 := by simp [buildMap, h1i]
      rw [hi_eq]
      by_cases h1j : j.1 < a
      · simp [buildMap, h1j, hij']
      · by_cases h2j : j.1 < a + k
        · simp [buildMap, h1j, h2j]; omega
        · simp [buildMap, h1j, h2j]; omega
    · by_cases h2i : i.1 < a + k
      · have hi_eq : (buildMap h i).1 = a + (h ⟨i.1 - a, by omega⟩).1 := by
          simp [buildMap, h1i, h2i]
        rw [hi_eq]
        have h1j : ¬ j.1 < a := by omega
        by_cases h2j : j.1 < a + k
        · have hj_eq : (buildMap h j).1 = a + (h ⟨j.1 - a, by omega⟩).1 := by
            simp [buildMap, h1j, h2j]
          rw [hj_eq]
          have hlt_idx : (⟨i.1 - a, by omega⟩ : Fin k) < ⟨j.1 - a, by omega⟩ := by
            show i.1 - a < j.1 - a; omega
          have := hh hlt_idx
          exact Nat.add_lt_add_left this a
        · have hj_eq : (buildMap h j).1 = j.1 - k + ℓ := by simp [buildMap, h1j, h2j]
          rw [hj_eq]
          have := (h ⟨i.1 - a, by omega⟩).2
          omega
      · have hi_eq : (buildMap h i).1 = i.1 - k + ℓ := by simp [buildMap, h1i, h2i]
        have h1j : ¬ j.1 < a := by omega
        have h2j : ¬ j.1 < a + k := by omega
        have hj_eq : (buildMap h j).1 = j.1 - k + ℓ := by simp [buildMap, h1j, h2j]
        rw [hi_eq, hj_eq]
        omega
  have hFG_eq : ∀ i, x (buildMap f i) = y (buildMap g i) := by
    intro i
    dsimp only [buildMap]
    split_ifs with h1 h2
    · apply hout; rw [mem_intervalSet_iff]; dsimp; omega
    · exact hfg ⟨i.1 - a, by omega⟩
    · apply hout; rw [mem_intervalSet_iff]; dsimp; omega
  refine ⟨fun i => buildMap f (Fin.cast hlen.symm i), fun i => buildMap g (Fin.cast hlen.symm i),
    ?_, ?_, fun i => hFG_eq _⟩
  · intro i j hij; exact hMono f hf (show Fin.cast hlen.symm i < Fin.cast hlen.symm j from hij)
  · intro i j hij; exact hMono g hg (show Fin.cast hlen.symm i < Fin.cast hlen.symm j from hij)

/-- **Lemma 1** (`lem:interval`): If `C = u + V` corrects `t` deletions and an interval `J`
of length `ℓ` supports `c < 2t - 1` independent parity checks in `V⊥`, then `ℓ ≤ c + R`,
where `R = dim(V⊥|_J)`. -/
theorem interval_length_le_add_rank {n t a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : CorrectsDeletions t (affineCode u V))
    (hc : Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (intervalSet a ℓ ha)) < 2 * t - 1) :
    ℓ ≤ Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (intervalSet a ℓ ha)) +
        Module.finrank (ZMod 2) ((dualSpace V).map (restrictInterval a ℓ ha)) := by
  classical
  cases ℓ with
  | zero => exact Nat.zero_le _
  | succ m =>
    set c := Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (intervalSet a (m + 1) ha))
    set R := Module.finrank (ZMod 2) ((dualSpace V).map (restrictInterval a (m + 1) ha))
    set P_V := V.map (restrictInterval a (m + 1) ha)
    set W := localSupportedV V a (m + 1) ha
    have hPV_rank : Module.finrank (ZMod 2) P_V + c = m + 1 := finrank_proj_add_supported ha V
    have hW_rank : Module.finrank (ZMod 2) W + R = m + 1 := finrank_localSupportedV_add_restricted ha V
    set U := P_V.map (derivMap m)
    have hcodim : Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ U) ≤ c := by
      have hq := Submodule.finrank_quotient_add_finrank U
      rw [Module.finrank_fin_fun] at hq
      have hker := ((derivMap m).domRestrict P_V).finrank_range_add_finrank_ker
      have hrange_eq : LinearMap.range ((derivMap m).domRestrict P_V) = U := by
        ext v; simp [U, Submodule.mem_map]
      have hker_le : Module.finrank (ZMod 2) (LinearMap.ker ((derivMap m).domRestrict P_V)) ≤ 1 := by
        let incl : LinearMap.ker ((derivMap m).domRestrict P_V) →ₗ[ZMod 2]
            LinearMap.ker (derivMap m) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective incl := fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker (derivMap m) => z.1) h))
        calc Module.finrank (ZMod 2) (LinearMap.ker ((derivMap m).domRestrict P_V))
            ≤ Module.finrank (ZMod 2) (LinearMap.ker (derivMap m)) :=
              incl.finrank_le_finrank_of_injective hinj
          _ ≤ 1 := finrank_ker_derivMap_le_one m
      rw [hrange_eq] at hker
      omega
    set u_J := restrictInterval a (m + 1) ha u
    obtain ⟨S, hSmem, hScard⟩ := exists_small_prefix_subset U (derivMap m u_J)
    set v₀ : Fin m → ZMod 2 := ∑ k ∈ S, prefixVec m k
    have hdiff : derivMap m u_J - v₀ ∈ U := hSmem
    rcases hdiff with ⟨p_v, hp_v, hp_eq⟩
    let z : Fin (m + 1) → ZMod 2 := u_J + p_v
    have hz_deriv : derivMap m z = v₀ := by
      change derivMap m (u_J + p_v) = v₀
      rw [map_add, hp_eq]
      ext j
      exact zmod2_add_sub_cancel (derivMap m u_J j) (v₀ j)
    set h := (runEnds (derivMap m z)).card
    have hh_bound : h + 1 ≤ t := by
      have h2 := two_mul_card_runEnds_le S
      have h2' : 2 * h ≤ S.card + 1 := by simpa only [h, hz_deriv, v₀] using h2
      omega
    obtain ⟨hh_le_m, f, g, hf, hg, hgf, hzfg⟩ := exists_self_aligning_pairs z
    by_contra hgt
    push Not at hgt
    let Φ : P_V × W →ₗ[ZMod 2] (Fin (m - h) → ZMod 2) :=
      { toFun := fun p r => p.1.1 (f r) + p.1.1 (g r) + p.2.1 (g r)
        map_add' := fun p q => by
          ext r; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]; ring
        map_smul' := fun α p => by
          ext r; simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
    have hfiber : Module.finrank (ZMod 2)
        (LinearMap.ker (Φ.comp (LinearMap.inl (ZMod 2) P_V W))) ≤ h + 1 := by
      let compSet : Finset (Fin (m + 1)) := Finset.univ \ (Finset.univ.image f)
      let res : LinearMap.ker (Φ.comp (LinearMap.inl (ZMod 2) P_V W)) →ₗ[ZMod 2]
          (compSet → ZMod 2) :=
        { toFun := fun x i => x.1.1 i.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective res := by
        intro x y hxy
        have hzero : ∀ i : Fin (m + 1), (x.1.1 - y.1.1) i = 0 := by
          intro ⟨i, hi⟩
          induction i using Nat.strong_induction_on with
          | ind i ih =>
            by_cases hmem : (⟨i, hi⟩ : Fin (m + 1)) ∈ Finset.univ.image f
            · rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
              have hx_eq : x.1.1 (f r) + x.1.1 (g r) = 0 := by
                have h0 : (Φ (x.1, 0)) r = 0 := congrFun x.2 r
                simpa [Φ] using h0
              have hy_eq : y.1.1 (f r) + y.1.1 (g r) = 0 := by
                have h0 : (Φ (y.1, 0)) r = 0 := congrFun y.2 r
                simpa [Φ] using h0
              have hdiff_eq : (x.1.1 - y.1.1) (f r) + (x.1.1 - y.1.1) (g r) = 0 := by
                simp only [Pi.sub_apply]
                linear_combination hx_eq - hy_eq
              have hgr_lt : (g r).1 < i := by
                have := hgf r; rw [hr] at this; exact this
              have hgr0 : (x.1.1 - y.1.1) (g r) = 0 := ih (g r).1 hgr_lt (g r).2
              rw [hr, hgr0, add_zero] at hdiff_eq
              exact hdiff_eq
            · have hc_mem : (⟨i, hi⟩ : Fin (m + 1)) ∈ compSet :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩
              have hres : x.1.1 ⟨i, hi⟩ = y.1.1 ⟨i, hi⟩ := congrFun hxy ⟨⟨i, hi⟩, hc_mem⟩
              show x.1.1 ⟨i, hi⟩ - y.1.1 ⟨i, hi⟩ = 0
              rw [hres, sub_self]
        apply Subtype.ext; apply Subtype.ext; ext i
        exact sub_eq_zero.mp (hzero i)
      have hcard_comp : compSet.card = h + 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
        omega
      calc Module.finrank (ZMod 2) (LinearMap.ker (Φ.comp (LinearMap.inl (ZMod 2) P_V W)))
          ≤ Module.finrank (ZMod 2) (compSet → ZMod 2) := res.finrank_le_finrank_of_injective hinj
        _ = Fintype.card compSet := Module.finrank_pi (ZMod 2)
        _ = h + 1 := by rw [Fintype.card_coe, hcard_comp]
    have hdim_adv : Module.finrank (ZMod 2) (Fin (m - h) → ZMod 2) +
        Module.finrank (ZMod 2) (LinearMap.ker (Φ.comp (LinearMap.inl (ZMod 2) P_V W))) <
        Module.finrank (ZMod 2) P_V + Module.finrank (ZMod 2) W := by
      rw [Module.finrank_fin_fun]
      omega
    obtain ⟨⟨⟨x₀, hx₀⟩, ⟨d, hd⟩⟩, hΦ0, hd_ne⟩ := local_system_nonzero_difference Φ hdim_adv
    have hsum_PV : p_v + x₀ ∈ P_V := P_V.add_mem hp_v hx₀
    rcases hsum_PV with ⟨v_glob, hv_glob, hv_eq⟩
    let x_code : Fin n → ZMod 2 := u + v_glob
    let y_code : Fin n → ZMod 2 := x_code + zeroExtendInterval a (m + 1) ha d
    have hx_mem : x_code ∈ affineCode u V := by
      show (u + v_glob) - u ∈ V
      simpa using hv_glob
    have hy_mem : y_code ∈ affineCode u V := add_mem_affineCode hx_mem hd
    have hxy_ne : x_code ≠ y_code := by
      intro hxy
      have h0 : zeroExtendInterval a (m + 1) ha d = 0 := by
        have := congrArg (· - x_code) hxy
        simpa [y_code] using this.symm
      have hd0 : d = 0 := zeroExtendInterval_injective ha (by simpa using h0)
      exact hd_ne (Subtype.ext hd0)
    have hsub : HasCommonSubseq x_code y_code ((n - (m + 1)) + (m - h)) := by
      refine glue_common_subseq ha ?_ f g hf hg ?_
      · intro i hi
        simp only [y_code, Pi.add_apply, zeroExtendInterval_outside ha d i hi, add_zero]
      · intro r
        have hx_loc : restrictInterval a (m + 1) ha x_code = z + x₀ := by
          change restrictInterval a (m + 1) ha (u + v_glob) = (u_J + p_v) + x₀
          rw [map_add, hv_eq, add_assoc]
        have hy_loc : restrictInterval a (m + 1) ha y_code = z + x₀ + d := by
          change restrictInterval a (m + 1) ha (x_code + zeroExtendInterval a (m + 1) ha d) =
            z + x₀ + d
          rw [map_add, hx_loc, restrictInterval_zeroExtendInterval]
        have hxf : x_code (intervalEmbed a (m + 1) ha (f r)) = z (f r) + x₀ (f r) :=
          congrFun hx_loc (f r)
        have hyg : y_code (intervalEmbed a (m + 1) ha (g r)) = z (g r) + x₀ (g r) + d (g r) :=
          congrFun hy_loc (g r)
        rw [hxf, hyg, hzfg r]
        have hΦr : x₀ (f r) + x₀ (g r) + d (g r) = 0 := congrFun hΦ0 r
        have hgoal : x₀ (f r) = x₀ (g r) + d (g r) := by
          have : x₀ (f r) + (x₀ (g r) + d (g r)) = 0 := by
            rw [← add_assoc]; exact hΦr
          exact zmod2_eq_of_add_eq_zero this
        rw [hgoal, add_assoc]
    have hlen_ge : n - t ≤ (n - (m + 1)) + (m - h) := by omega
    exact hC x_code hx_mem y_code hy_mem hxy_ne (hasCommonSubseq_mono hsub hlen_ge)

/-! ### 6. Greedy Interval Partition and Theorem 1 -/

theorem finrank_sup_supportedChecks_disjoint {n : ℕ}
    (D : Submodule (ZMod 2) (Fin n → ZMod 2))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    Module.finrank (ZMod 2) (supportedChecks D A) +
      Module.finrank (ZMod 2) (supportedChecks D B) =
    Module.finrank (ZMod 2) ((supportedChecks D A ⊔ supportedChecks D B : Submodule (ZMod 2) _)) := by
  have hinf : supportedChecks D A ⊓ supportedChecks D B = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvA, hvB⟩
    ext i
    by_cases hi : i ∈ A
    · exact hvB.2 i (Finset.disjoint_left.mp hdisj hi)
    · exact hvA.2 i hi
  have h := Submodule.finrank_sup_add_finrank_inf_eq (supportedChecks D A) (supportedChecks D B)
  rw [hinf, finrank_bot, add_zero] at h
  exact h.symm

theorem finrank_restrict_add_disjoint_supported_le {n a ℓ : ℕ} (ha : a + ℓ ≤ n)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) (S : Finset (Fin n))
    (hdisj : Disjoint S (intervalSet a ℓ ha)) :
    Module.finrank (ZMod 2) (D.map (restrictInterval a ℓ ha)) +
      Module.finrank (ZMod 2) (supportedChecks D S) ≤ Module.finrank (ZMod 2) D := by
  have hker := ((restrictInterval a ℓ ha).domRestrict D).finrank_range_add_finrank_ker
  have hrange : LinearMap.range ((restrictInterval a ℓ ha).domRestrict D) =
      D.map (restrictInterval a ℓ ha) := by
    ext v; simp [Submodule.mem_map]
  rw [hrange] at hker
  let incl : supportedChecks D S →ₗ[ZMod 2] LinearMap.ker ((restrictInterval a ℓ ha).domRestrict D) :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, by
        ext j
        exact v.2.2 _ (Finset.disjoint_right.mp hdisj (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun x y h =>
    Subtype.ext (congrArg (fun z => z.1.1) h)
  have hle := incl.finrank_le_finrank_of_injective hinj
  omega

theorem exists_greedy_partition {n s : ℕ} (hs : 0 < s)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∀ k : ℕ, ∀ start : ℕ, n - start = k → start ≤ n →
      ∃ (p : ℕ) (cuts : ℕ → ℕ),
        cuts 0 = start ∧
        (∀ i < p, cuts i < cuts (i + 1)) ∧
        cuts p ≤ n ∧
        (∀ i (hi : i < p),
          ∃ (h1 : cuts i + (cuts (i + 1) - cuts i) ≤ n),
            Module.finrank (ZMod 2)
              (supportedChecks D (intervalSet (cuts i) (cuts (i + 1) - cuts i) h1)) = s ∧
            ∀ (h2 : cuts i + (cuts (i + 1) - cuts i - 1) ≤ n),
              Module.finrank (ZMod 2)
                (supportedChecks D (intervalSet (cuts i) (cuts (i + 1) - cuts i - 1) h2)) = s - 1) ∧
        (∀ (hrem : cuts p + (n - cuts p) ≤ n),
          Module.finrank (ZMod 2)
            (supportedChecks D (intervalSet (cuts p) (n - cuts p) hrem)) < s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro start hk hstart
    by_cases hfull : Module.finrank (ZMod 2)
        (supportedChecks D (intervalSet start (n - start) (by omega))) < s
    · refine ⟨0, fun _ => start, rfl, fun i hi => by omega, hstart,
        fun i hi => by omega, fun hrem => hfull⟩
    · have hex : ∃ ℓ : ℕ, ∃ hℓ : start + ℓ ≤ n,
          s ≤ Module.finrank (ZMod 2) (supportedChecks D (intervalSet start ℓ hℓ)) :=
        ⟨n - start, by omega, Nat.le_of_not_lt hfull⟩
      classical
      let ℓ₀ := Nat.find hex
      obtain ⟨hℓ₀, hrank_ge⟩ := Nat.find_spec hex
      have hℓ₀_pos : 0 < ℓ₀ := by
        by_contra h0
        have hℓ0 : ℓ₀ = 0 := by omega
        have hbot : supportedChecks D (intervalSet start ℓ₀ hℓ₀) = ⊥ := by
          rw [eq_bot_iff]
          intro v hv
          ext i
          apply hv.2 i
          rw [mem_intervalSet_iff]; omega
        rw [hbot, finrank_bot] at hrank_ge
        omega
      have hprev_lt : Module.finrank (ZMod 2)
          (supportedChecks D (intervalSet start (ℓ₀ - 1) (by omega))) < s := by
        by_contra hge
        exact Nat.find_min hex (by omega : ℓ₀ - 1 < ℓ₀) ⟨by omega, Nat.le_of_not_lt hge⟩
      have hstep : Module.finrank (ZMod 2) (supportedChecks D (intervalSet start ℓ₀ hℓ₀)) ≤
          Module.finrank (ZMod 2)
            (supportedChecks D (intervalSet start (ℓ₀ - 1) (by omega))) + 1 := by
        let lastIdx : Fin n := ⟨start + (ℓ₀ - 1), by omega⟩
        have hnot : lastIdx ∉ intervalSet start (ℓ₀ - 1) (by omega) := by
          rw [mem_intervalSet_iff]; dsimp [lastIdx]; omega
        have hins : intervalSet start ℓ₀ hℓ₀ =
            insert lastIdx (intervalSet start (ℓ₀ - 1) (by omega)) := by
          ext i
          simp only [mem_intervalSet_iff, Finset.mem_insert, Fin.ext_iff, lastIdx]
          omega
        rw [hins]
        exact supportedChecks_insert_finrank_le D _ lastIdx hnot
      have hrank_eq : Module.finrank (ZMod 2) (supportedChecks D (intervalSet start ℓ₀ hℓ₀)) = s := by
        have hge : s ≤ Module.finrank (ZMod 2) (supportedChecks D (intervalSet start ℓ₀ hℓ₀)) := hrank_ge
        omega
      have hprev_eq : Module.finrank (ZMod 2)
          (supportedChecks D (intervalSet start (ℓ₀ - 1) (by omega))) = s - 1 := by
        omega
      obtain ⟨p', cuts', hcuts0, hcuts_inc, hcuts_le, hcuts_int, hcuts_rem⟩ :=
        ih (n - (start + ℓ₀)) (by omega) (start + ℓ₀) rfl hℓ₀
      let cuts : ℕ → ℕ := fun i => match i with
        | 0 => start
        | j + 1 => cuts' j
      refine ⟨p' + 1, cuts, rfl, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => dsimp [cuts]; rw [hcuts0]; omega
        | succ j => exact hcuts_inc j (by omega)
      · exact hcuts_le
      · intro i hi
        cases i with
        | zero =>
          dsimp [cuts]
          have h1_bound : start + (cuts' 0 - start) ≤ n := by rw [hcuts0]; omega
          refine ⟨h1_bound, ?_, ?_⟩
          · have hset : intervalSet start (cuts' 0 - start) h1_bound =
                intervalSet start ℓ₀ hℓ₀ := by
              ext x; simp only [mem_intervalSet_iff, hcuts0]; omega
            rw [hset]; exact hrank_eq
          · intro h2
            have hset : intervalSet start (cuts' 0 - start - 1) h2 =
                intervalSet start (ℓ₀ - 1) (by omega) := by
              ext x; simp only [mem_intervalSet_iff, hcuts0]; omega
            rw [hset]; exact hprev_eq
        | succ j => exact hcuts_int j (by omega)
      · exact hcuts_rem

theorem sum_finrank_supportedChecks_le {n : ℕ}
    (D : Submodule (ZMod 2) (Fin n → ZMod 2))
    (m : ℕ) (S : Fin m → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∑ i : Fin m, Module.finrank (ZMod 2) (supportedChecks D (S i)) ≤
      Module.finrank (ZMod 2) (supportedChecks D (Finset.univ.biUnion S)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    let S' : Fin k → Finset (Fin n) := fun i => S i.castSucc
    have hdisj' : Pairwise (fun i j => Disjoint (S' i) (S' j)) := fun i j hij =>
      hdisj (fun h => hij (Fin.castSucc_injective k h))
    have hih := ih S' hdisj'
    let U' := Finset.univ.biUnion S'
    have hdisj_last : Disjoint U' (S (Fin.last k)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxL
      rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) hxi hxL
    have hsup_eq := finrank_sup_supportedChecks_disjoint D U' (S (Fin.last k)) hdisj_last
    have hsup_le : supportedChecks D U' ⊔ supportedChecks D (S (Fin.last k)) ≤
        supportedChecks D (Finset.univ.biUnion S) := by
      refine sup_le ?_ ?_
      · intro v hv
        refine ⟨hv.1, fun j hj => hv.2 j (fun hjU => hj ?_)⟩
        rcases Finset.mem_biUnion.mp hjU with ⟨i, _, hji⟩
        exact Finset.mem_biUnion.mpr ⟨i.castSucc, Finset.mem_univ _, hji⟩
      · intro v hv
        refine ⟨hv.1, fun j hj => hv.2 j (fun hjL => hj ?_)⟩
        exact Finset.mem_biUnion.mpr ⟨Fin.last k, Finset.mem_univ _, hjL⟩
    have hle_fin := Submodule.finrank_mono hsup_le
    have hsup_eq' : Module.finrank (ZMod 2) (supportedChecks D (Finset.univ.biUnion S')) +
        Module.finrank (ZMod 2) (supportedChecks D (S (Fin.last k))) =
        Module.finrank (ZMod 2) ((supportedChecks D U' ⊔ supportedChecks D (S (Fin.last k)) : Submodule (ZMod 2) _)) :=
      hsup_eq
    rw [Fin.sum_univ_castSucc]
    change ∑ i : Fin k, Module.finrank (ZMod 2) (supportedChecks D (S' i)) +
        Module.finrank (ZMod 2) (supportedChecks D (S (Fin.last k))) ≤ _
    omega

theorem sum_range_sub_cuts (cuts : ℕ → ℕ) (p : ℕ)
    (h0 : cuts 0 = 0) (hinc : ∀ i < p, cuts i ≤ cuts (i + 1)) :
    ∑ i ∈ Finset.range p, (cuts (i + 1) - cuts i) = cuts p := by
  induction p with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hinc i (by omega))]
    have := hinc k (by omega)
    omega

/-- **Theorem 1** (`th:lower`): For all `1 ≤ t ≤ n` and `s = 2t - 1`,
`⌈2 √(s (n + s + 1))⌉ - 3 s ≤ A_t(n)`. -/
theorem affine_deletion_converse {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ⌈2 * Real.sqrt (((2 * t - 1 : ℕ) : ℝ) * ((n : ℝ) + (2 * t - 1 : ℕ) + 1))⌉ -
      3 * ((2 * t - 1 : ℕ) : ℤ) ≤ (minAffineRedundancy n t : ℤ) := by
  classical
  set s : ℕ := 2 * t - 1
  have hs_pos : 0 < s := by omega
  have hbound_nat : ∀ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
      CorrectsDeletions t (affineCode u V) →
      ⌈2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))⌉ ≤
        (affineRedundancy V : ℤ) + 3 * (s : ℤ) := by
    intro u V hC
    obtain ⟨p, cuts, hcuts0, hcuts_inc, hcuts_le, hcuts_int, hcuts_rem⟩ :=
      exists_greedy_partition hs_pos (dualSpace V) n 0 (by omega) (Nat.zero_le n)
    have hcuts_mono : ∀ i j, i ≤ j → j ≤ p → cuts i ≤ cuts j := by
      intro i j hij hjp
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        rw [hi0]
      | succ k ih =>
        by_cases hik : i ≤ k
        · exact le_trans (ih hik (by omega)) (le_of_lt (hcuts_inc k (by omega)))
        · have hik' : i = k + 1 := by omega
          rw [hik']
    have hcuts_le_n : ∀ i ≤ p, cuts i ≤ n := fun i hi =>
      le_trans (hcuts_mono i p hi le_rfl) hcuts_le
    let Iset : Fin p → Finset (Fin n) := fun i =>
      intervalSet (cuts i.1) (cuts (i.1 + 1) - cuts i.1) (by
        have := hcuts_le_n (i.1 + 1) (by omega)
        have := hcuts_inc i.1 i.2
        omega)
    have hI_disj : Pairwise (fun i j : Fin p => Disjoint (Iset i) (Iset j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [mem_intervalSet_iff] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := hcuts_mono (i.1 + 1) j.1 (by omega) (by omega)
        have := hcuts_inc i.1 i.2
        omega
      · have hle := hcuts_mono (j.1 + 1) i.1 (by omega) (by omega)
        have := hcuts_inc j.1 j.2
        omega
    have hI_rank : ∀ i : Fin p, Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (Iset i)) = s := by
      intro i
      obtain ⟨_, h1, _⟩ := hcuts_int i.1 i.2
      exact h1
    have hps_le_r : p * s ≤ affineRedundancy V := by
      have hsum := sum_finrank_supportedChecks_le (dualSpace V) p Iset hI_disj
      have h1 : ∑ i : Fin p, Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (Iset i)) = p * s := by
        simp [hI_rank]
      have h2 : Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (Finset.univ.biUnion Iset)) ≤
          affineRedundancy V :=
        Submodule.finrank_mono (fun v hv => hv.1)
      omega
    have hfull : ∀ i ∈ Finset.range p,
        ((cuts (i + 1) - cuts i : ℕ) : ℝ) ≤ (affineRedundancy V : ℝ) - (p : ℝ) * (s : ℝ) + 2 * (s : ℝ) := by
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have hinc := hcuts_inc i hip
      have hle_n := hcuts_le_n (i + 1) (by omega)
      have hlen_sub : cuts i + (cuts (i + 1) - cuts i - 1) ≤ n := by omega
      obtain ⟨_, _, hprev⟩ := hcuts_int i hip
      have hc_eq := hprev hlen_sub
      have hlem := interval_length_le_add_rank hlen_sub u V hC (by omega : _ < 2 * t - 1)
      let otherSet : Finset (Fin n) :=
        (Finset.univ.filter (fun j : Fin p => j.1 ≠ i)).biUnion Iset
      have hdisj_other : Disjoint otherSet (intervalSet (cuts i) (cuts (i + 1) - cuts i - 1) hlen_sub) := by
        rw [Finset.disjoint_left]
        intro x hxO hxI
        rcases Finset.mem_biUnion.mp hxO with ⟨j, hjf, hxj⟩
        have hji : j.1 ≠ i := (Finset.mem_filter.mp hjf).2
        have hxIi : x ∈ Iset ⟨i, hip⟩ := by
          dsimp [Iset]
          rw [mem_intervalSet_iff] at hxI ⊢; omega
        exact Finset.disjoint_left.mp (hI_disj (fun h => hji (congrArg Fin.val h))) hxj hxIi
      have hother_dim : (p - 1) * s ≤ Module.finrank (ZMod 2) (supportedChecks (dualSpace V) otherSet) := by
        let e : Fin (p - 1) ↪ Fin p :=
          ⟨fun k => if hk : k.1 < i then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩, by
            intro a b hab
            dsimp at hab
            split_ifs at hab with ha hb hb
            · exact Fin.ext (by have := congrArg Fin.val hab; exact this)
            · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
            · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
            · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩
        let S' : Fin (p - 1) → Finset (Fin n) := fun k => Iset (e k)
        have hdisj' : Pairwise (fun a b => Disjoint (S' a) (S' b)) := fun a b hab =>
          hI_disj (fun h => hab (e.injective h))
        have hsum' := sum_finrank_supportedChecks_le (dualSpace V) (p - 1) S' hdisj'
        have hsub : Finset.univ.biUnion S' ⊆ otherSet := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
          refine Finset.mem_biUnion.mpr ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxk⟩
          change (if hk : k.1 < i then (⟨k.1, by omega⟩ : Fin p) else ⟨k.1 + 1, by omega⟩).1 ≠ i
          split_ifs with hk <;> simp <;> omega
        have hmono : Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (Finset.univ.biUnion S')) ≤
            Module.finrank (ZMod 2) (supportedChecks (dualSpace V) otherSet) :=
          Submodule.finrank_mono (fun v hv => ⟨hv.1, fun x hx => hv.2 x (fun h => hx (hsub h))⟩)
        have hval : ∑ k : Fin (p - 1), Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (S' k)) =
            (p - 1) * s := by
          simp [S', hI_rank]
        omega
      have hR_bound : Module.finrank (ZMod 2) ((dualSpace V).map (restrictInterval (cuts i) (cuts (i + 1) - cuts i - 1) hlen_sub)) +
          Module.finrank (ZMod 2) (supportedChecks (dualSpace V) otherSet) ≤ affineRedundancy V :=
        finrank_restrict_add_disjoint_supported_le hlen_sub (dualSpace V) otherSet hdisj_other
      have hlen_nat : cuts (i + 1) - cuts i + p * s ≤ affineRedundancy V + 2 * s := by
        have hp1 : 1 ≤ p := by omega
        have hmul : (p - 1) * s + s = p * s := by
          calc (p - 1) * s + s = (p - 1 + 1) * s := by ring
            _ = p * s := by rw [Nat.sub_add_cancel hp1]
        omega
      have hcast : ((cuts (i + 1) - cuts i : ℕ) : ℝ) + (p : ℝ) * (s : ℝ) ≤
          (affineRedundancy V : ℝ) + 2 * (s : ℝ) := by exact_mod_cast hlen_nat
      linarith
    have hsum_cuts : ∑ i ∈ Finset.range p, ((cuts (i + 1) - cuts i : ℕ) : ℝ) = (cuts p : ℝ) := by
      have hnat := sum_range_sub_cuts cuts p hcuts0 (fun i hi => le_of_lt (hcuts_inc i hi))
      exact_mod_cast hnat
    have hsuffix : (n : ℝ) - ∑ i ∈ Finset.range p, ((cuts (i + 1) - cuts i : ℕ) : ℝ) ≤
        (affineRedundancy V : ℝ) - (p : ℝ) * (s : ℝ) + (s : ℝ) - 1 := by
      rw [hsum_cuts]
      have hrem_le : cuts p + (n - cuts p) ≤ n := by omega
      have hc_lt := hcuts_rem hrem_le
      have hlem := interval_length_le_add_rank hrem_le u V hC hc_lt
      let allI : Finset (Fin n) := Finset.univ.biUnion Iset
      have hdisj_rem : Disjoint allI (intervalSet (cuts p) (n - cuts p) hrem_le) := by
        rw [Finset.disjoint_left]
        intro x hxA hxR
        rcases Finset.mem_biUnion.mp hxA with ⟨j, _, hxj⟩
        rw [mem_intervalSet_iff] at hxj hxR
        have hle := hcuts_mono (j.1 + 1) p (by omega) le_rfl
        have := hcuts_inc j.1 j.2
        omega
      have hall_dim : p * s ≤ Module.finrank (ZMod 2) (supportedChecks (dualSpace V) allI) := by
        have hsum := sum_finrank_supportedChecks_le (dualSpace V) p Iset hI_disj
        have h1 : ∑ i : Fin p, Module.finrank (ZMod 2) (supportedChecks (dualSpace V) (Iset i)) = p * s := by
          simp [hI_rank]
        simpa [allI, h1] using hsum
      have hR_bound : Module.finrank (ZMod 2) ((dualSpace V).map (restrictInterval (cuts p) (n - cuts p) hrem_le)) +
          Module.finrank (ZMod 2) (supportedChecks (dualSpace V) allI) ≤ affineRedundancy V :=
        finrank_restrict_add_disjoint_supported_le hrem_le (dualSpace V) allI hdisj_rem
      have hrem_nat : (n - cuts p) + p * s + 1 ≤ affineRedundancy V + s := by omega
      have hcast1 : ((n - cuts p : ℕ) : ℝ) + (p : ℝ) * (s : ℝ) + 1 ≤ (affineRedundancy V : ℝ) + (s : ℝ) := by
        exact_mod_cast hrem_nat
      have hcast2 : ((n - cuts p : ℕ) : ℝ) = (n : ℝ) - (cuts p : ℝ) :=
        Nat.cast_sub hcuts_le
      linarith
    exact partition_ceiling p (fun i => ((cuts (i + 1) - cuts i : ℕ) : ℝ)) (n : ℝ)
      (s : ℤ) (affineRedundancy V : ℤ) (by exact_mod_cast hs_pos) (by positivity) (by positivity)
      hfull hsuffix
  have hnonempty := affineRedundancy_set_nonempty n t
  obtain ⟨u, V, hC, hmin⟩ : ∃ u V, CorrectsDeletions t (affineCode u V) ∧
      affineRedundancy V = minAffineRedundancy n t := Nat.sInf_mem hnonempty
  have h := hbound_nat u V hC
  rw [hmin] at h
  omega

end InfoTheory.PaperProofs.AffineDeletionRedundancy
