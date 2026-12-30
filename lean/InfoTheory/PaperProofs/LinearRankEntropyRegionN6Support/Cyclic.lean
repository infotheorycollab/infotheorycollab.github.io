import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Tools

/-!
# The coordinate-sum-zero cycle configurations `p_m`
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

section Perm

variable {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Functions supported on `I`. -/
def fsupp (K : Type u) [Field K] (I : Finset ι) : Submodule K (ι → K) :=
  box fun i => if i ∈ I then ⊤ else ⊥

theorem mem_fsupp {I : Finset ι} {x : ι → K} : x ∈ fsupp K I ↔ ∀ i ∉ I, x i = 0 := by
  rw [fsupp, mem_box]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem rdim_fsupp (I : Finset ι) : rdim (fsupp K I) = I.card := by
  rw [fsupp, rdim_box]
  have (i : ι) : rdim (if i ∈ I then (⊤ : Submodule K K) else ⊥) = if i ∈ I then 1 else 0 := by
    split_ifs
    · rw [rdim_top]; simp
    · simp
  simp [this]

/-- The coordinate sum. -/
def csum (K : Type u) [Field K] (ι : Type) [Fintype ι] : (ι → K) →ₗ[K] K := ∑ i, LinearMap.proj i

@[simp] theorem csum_apply (x : ι → K) : csum K ι x = ∑ i, x i := by simp [csum]

/-- The coordinate-sum-zero space. -/
abbrev Zsum (K : Type u) [Field K] (ι : Type) [Fintype ι] : Type u := LinearMap.ker (csum K ι)

/-- Sum-zero functions supported on `I`. -/
def zsupp (K : Type u) [Field K] (I : Finset ι) : Submodule K (Zsum K ι) :=
  (fsupp K I).comap (LinearMap.ker (csum K ι)).subtype

theorem mem_zsupp {I : Finset ι} {x : Zsum K ι} : x ∈ zsupp K I ↔ ∀ i ∉ I, x.1 i = 0 := mem_fsupp

theorem rdim_zsupp {I : Finset ι} (hI : I.Nonempty) : rdim (zsupp K I) = I.card - 1 := by
  have h1 := rdim_eq_inf_ker_add_map (csum K ι) (fsupp K I)
  have h2 : (fsupp K I).map (csum K ι) = ⊤ := by
    obtain ⟨i, hi⟩ := hI
    refine eq_top_iff.2 fun y _ => ⟨Pi.single i y, mem_fsupp.2 fun j hj => ?_, by simp⟩
    exact Pi.single_eq_of_ne (fun h => hj (by rwa [h])) _
  have h3 : rdim (zsupp K I) = rdim (fsupp K I ⊓ LinearMap.ker (csum K ι)) := by
    rw [zsupp, ← rdim_map_inj _ (Submodule.injective_subtype _), Submodule.map_comap_subtype,
      inf_comm]
  rw [h2, rdim_top, rdim_fsupp] at h1
  rw [h3]
  simp at h1
  linarith

theorem zsupp_mono {I J : Finset ι} (h : I ⊆ J) : zsupp K I ≤ zsupp K J :=
  fun _ hx => mem_zsupp.2 fun i hi => mem_zsupp.1 hx i fun h' => hi (h h')

theorem zsupp_inf (I J : Finset ι) : zsupp K I ⊓ zsupp K J = zsupp K (I ∩ J) := by
  ext x
  simp only [Submodule.mem_inf, mem_zsupp, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi
  · exact fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩

theorem zsupp_singleton (i : ι) : zsupp K ({i} : Finset ι) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h := mem_zsupp.1 hx
  have h0 : ∑ j, x.1 j = 0 := (csum_apply (K := K) x.1).symm.trans (LinearMap.mem_ker.1 x.2)
  rw [Finset.sum_eq_single i (fun j _ hj => h j (by simpa using hj)) (by simp)] at h0
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = i
  · rw [hj]; exact h0
  · exact h j (by simpa using hj)

/-- The union bound for sum-zero spaces with overlapping supports. -/
theorem rdim_zsupp_sup {I J : Finset ι} (h : (I ∩ J).Nonempty) :
    rdim (zsupp K I ⊔ zsupp K J) = (I ∪ J).card - 1 := by
  have h1 := rdim_sup_add_inf (zsupp K I) (zsupp K J)
  rw [zsupp_inf, rdim_zsupp h, rdim_zsupp (h.mono Finset.inter_subset_left),
    rdim_zsupp (h.mono Finset.inter_subset_right)] at h1
  have h2 : ((I ∪ J).card : ℝ) + (I ∩ J).card = I.card + J.card := by
    exact_mod_cast Finset.card_union_add_card_inter I J
  linarith

/-- The permutation operator `e_i ↦ e_{σ i}` on the sum-zero space. -/
def permZ (K : Type u) [Field K] (σ : Equiv.Perm ι) : Zsum K ι ≃ₗ[K] Zsum K ι where
  toFun x := ⟨fun i => x.1 (σ.symm i), by
    have := x.2
    rw [LinearMap.mem_ker, csum_apply] at this ⊢
    rw [← this]; exact Equiv.sum_comp σ.symm x.1⟩
  invFun x := ⟨fun i => x.1 (σ i), by
    have := x.2
    rw [LinearMap.mem_ker, csum_apply] at this ⊢
    rw [← this]; exact Equiv.sum_comp σ x.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

@[simp] theorem permZ_apply (σ : Equiv.Perm ι) (x : Zsum K ι) (i : ι) :
    (permZ K σ x).1 i = x.1 (σ.symm i) := rfl

theorem map_permZ (σ : Equiv.Perm ι) (I : Finset ι) :
    (zsupp K I).map (permZ K σ : Zsum K ι →ₗ[K] Zsum K ι) = zsupp K (I.image σ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_zsupp.2 fun i hi => mem_zsupp.1 hy _ fun h => hi ?_
    exact Finset.mem_image.2 ⟨_, h, by simp⟩
  · intro hx
    refine ⟨(permZ K σ).symm x, mem_zsupp.2 fun i hi => ?_, by simp⟩
    refine mem_zsupp.1 hx (σ i) fun h => hi ?_
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
    rwa [← σ.injective hji]

end Perm

section Cycle

variable (K : Type u) [Field K] (m : ℕ)

/-- The cycle length `L = 2^{m+1} - 1`, written as `2N + 1` with `N = 2^m - 1`. -/
abbrev Lm (m : ℕ) : ℕ := 2 * (2 ^ m - 1) + 1

theorem Lm_two_mul (x : ZMod (Lm m)) :
    2 * x + (2 * ((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1) = 2 * x := by
  have : ((2 * (2 ^ m - 1) + 1 : ℕ) : ZMod (Lm m)) = 0 := ZMod.natCast_self _
  push_cast at this
  rw [this, add_zero]

/-- The shift by `N + 1`, a square root of the shift by one. -/
def tauP (m : ℕ) : Equiv.Perm (ZMod (Lm m)) := Equiv.addRight (((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1)

/-- Multiplication by two; its inverse is multiplication by `N + 1`. -/
def muP (m : ℕ) : Equiv.Perm (ZMod (Lm m)) where
  toFun x := 2 * x
  invFun x := (((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1) * x
  left_inv x := by linear_combination Lm_two_mul m 0 * x
  right_inv x := by linear_combination Lm_two_mul m 0 * x

theorem Lm_zero : 2 * ((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1 = 0 := by
  have := Lm_two_mul m 0; simpa using this

/-- The interval `{1, …, r}` of residues. -/
def intv (m r : ℕ) : Finset (ZMod (Lm m)) :=
  (Finset.range r).image fun k => ((k + 1 : ℕ) : ZMod (Lm m))

theorem cast_inj_of_lt {m a b : ℕ} (ha : a < Lm m) (hb : b < Lm m)
    (h : (a : ZMod (Lm m)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem card_intv {m r : ℕ} (hr : r ≤ Lm m) : (intv m r).card = r := by
  rw [intv, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  have ha' : a < r := by simpa using ha
  have hb' : b < r := by simpa using hb
  push_cast at h
  have h' : (a : ZMod (Lm m)) = b := add_right_cancel h
  exact cast_inj_of_lt (by omega) (by omega) h'

/-- The seed support `{1, 2, 4, …, 2^m}`. -/
def seedI (m : ℕ) : Finset (ZMod (Lm m)) :=
  (Finset.range (m + 1)).image fun k => ((2 ^ k : ℕ) : ZMod (Lm m))

theorem card_seedI {m : ℕ} (hm : 1 ≤ m) : (seedI m).card = m + 1 := by
  rw [seedI, Finset.card_image_of_injOn, Finset.card_range]
  have h2 : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  intro a ha b hb h
  have ha' : a < m + 1 := by simpa using ha
  have hb' : b < m + 1 := by simpa using hb
  have ha2 : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb2 : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h' : 2 ^ a = 2 ^ b :=
    cast_inj_of_lt (m := m) (by unfold Lm; omega) (by unfold Lm; omega) h
  exact Nat.pow_right_injective le_rfl h'

theorem seedI_subset (m : ℕ) : seedI m ⊆ intv m (2 ^ m) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  have hk' : k < m + 1 := by simpa using hk
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Finset.mem_image.2 ⟨2 ^ k - 1, by simp; omega, by rw [Nat.sub_add_cancel h1]⟩

theorem muP_seedI (m : ℕ) : (seedI m).image (muP m) = seedI m := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k < m + 1 := by simpa using hk
    change 2 * ((2 ^ k : ℕ) : ZMod (Lm m)) ∈ _
    by_cases h : k = m
    · subst h
      refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
      have h0 := Lm_zero k
      have h1 : ((2 ^ k : ℕ) : ZMod (Lm k)) = ((2 ^ k - 1 : ℕ) : ZMod (Lm k)) + 1 := by
        have : 2 ^ k = 2 ^ k - 1 + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
        conv_lhs => rw [this]
        push_cast; ring
      rw [h1]; push_cast at h0 ⊢; linear_combination -h0
    · refine Finset.mem_image.2 ⟨k + 1, by simp; omega, ?_⟩
      push_cast; ring
  · rw [Finset.card_image_of_injective _ (muP m).injective]

theorem tau_tau (m : ℕ) (x : ZMod (Lm m)) : tauP m (tauP m x) = x + 1 := by
  have h0 := Lm_zero m
  change x + (((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1) + (((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1) = _
  linear_combination h0

/-- `T² 𝒫` occupies `{2, …, N+2}`. -/
theorem intv_union (m : ℕ) (hm : 1 ≤ m) :
    intv m (2 ^ m) ∪ ((intv m (2 ^ m)).image (tauP m)).image (tauP m) = intv m (2 ^ m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h0 := Lm_zero m
  have hs (x : ZMod (Lm m)) : tauP m (tauP m x) = x + 1 := by
    change x + (_ + 1) + (_ + 1) = _
    linear_combination h0
  ext x
  simp only [Finset.mem_union, intv, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨k + 1, by omega, by rw [hs]; push_cast; ring⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < 2 ^ m
    · exact Or.inl ⟨k, h, rfl⟩
    · refine Or.inr ⟨_, ⟨_, ⟨k - 1, by omega, rfl⟩, rfl⟩, ?_⟩
      rw [hs]
      have : k = k - 1 + 1 := by omega
      conv_rhs => rw [this]
      push_cast; ring

theorem intv_inter_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (intv m (2 ^ m) ∩ ((intv m (2 ^ m)).image (tauP m)).image (tauP m)).Nonempty := by
  have h2 : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨((1 + 1 : ℕ) : ZMod (Lm m)), Finset.mem_inter.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.2 ⟨1, by simp; omega, rfl⟩
  · refine Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨((0 + 1 : ℕ) : ZMod (Lm m)),
      Finset.mem_image.2 ⟨0, by simp, rfl⟩, rfl⟩, ?_⟩
    rw [tau_tau]; push_cast; ring

/-- `𝒫` and `T𝒫` share only the residue `1`. -/
theorem intv_inter_tau (m : ℕ) :
    intv m (2 ^ m) ∩ (intv m (2 ^ m)).image (tauP m) ⊆ {1} := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h2
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  have ha' : a < 2 ^ m := by simpa using ha
  have hb' : b < 2 ^ m := by simpa using hb
  have h3 : ((b + (2 ^ m - 1) + 1 : ℕ) : ZMod (Lm m)) = (a : ℕ) := by
    change ((b + 1 : ℕ) : ZMod (Lm m)) + (((2 ^ m - 1 : ℕ) : ZMod (Lm m)) + 1) = _ at hyx
    push_cast at hyx ⊢
    linear_combination hyx
  rw [Finset.mem_singleton]
  by_cases hb2 : b = 2 ^ m - 1
  · have h4 : ((b + (2 ^ m - 1) + 1 : ℕ) : ZMod (Lm m)) = ((0 : ℕ) : ZMod (Lm m)) := by
      rw [hb2, show 2 ^ m - 1 + (2 ^ m - 1) + 1 = Lm m by unfold Lm; ring]
      simp
    rw [h4] at h3
    have := cast_inj_of_lt (by unfold Lm; omega) (by unfold Lm; omega) h3
    rw [← this]; simp
  · have := cast_inj_of_lt (by unfold Lm; omega) (by unfold Lm; omega) h3
    omega

/-- The configuration `p_m`: the sum-zero space of a cycle of length `2^{m+1} - 1`. -/
def cyc : Config K (Zsum K (ZMod (Lm m))) where
  T := permZ K (tauP m)
  M := permZ K (muP m)
  seed := zsupp K (seedI m)
  parity := zsupp K (intv m (2 ^ m))

theorem cyc_defB : (cyc K m).defB = 0 := by
  have : (cyc K m).bsOp = 0 := by
    refine LinearMap.ext fun x => Subtype.ext (funext fun i => ?_)
    have h0 := Lm_zero m
    have e : (tauP m).symm ((muP m).symm i) = (muP m).symm ((tauP m).symm ((tauP m).symm i)) := by
      apply (muP m).injective; apply (tauP m).injective; apply (tauP m).injective
      simp only [Equiv.apply_symm_apply]
      obtain ⟨j, rfl⟩ : ∃ j, i = (muP m) ((tauP m) j) := ⟨(tauP m).symm ((muP m).symm i), by simp⟩
      simp only [Equiv.symm_apply_apply]
      change 2 * j + (_ + 1) + (_ + 1) = 2 * (j + (_ + 1))
      ring
    simp only [Config.bsOp, cyc, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply]
    change x.1 ((tauP m).symm ((muP m).symm i)) -
      x.1 ((muP m).symm ((tauP m).symm ((tauP m).symm i))) = 0
    rw [e, sub_self]
  rw [Config.defB, this, LinearMap.range_zero, rdim_bot]

/-- **The corner family `p_m`.** Over every field and for every `m ≥ 1`:
`(D, P, S, a, v) = (2^{m+1} - 2, 2^m - 1, m, 0, 1)` with `b = c = e = 0`. -/
theorem cyc_values (hm : 1 ≤ m) :
    (finrank K (Zsum K (ZMod (Lm m))) : ℝ) = 2 ^ (m + 1) - 2 ∧ (cyc K m).pdim = 2 ^ m - 1 ∧
    (cyc K m).sdim = m ∧ (cyc K m).defA = 0 ∧ (cyc K m).defC = 0 ∧ (cyc K m).defD = 1 ∧
    (cyc K m).defE = 0 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hP : (intv m (2 ^ m)).card = 2 ^ m := card_intv (by unfold Lm; omega)
  have nP : (intv m (2 ^ m)).Nonempty := Finset.card_pos.1 (by omega)
  have nS : (seedI m).Nonempty := Finset.card_pos.1 (by rw [card_seedI hm]; omega)
  have hle : zsupp K (seedI m) ≤ zsupp K (intv m (2 ^ m)) := zsupp_mono (seedI_subset m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : zsupp K (Finset.univ : Finset (ZMod (Lm m))) = ⊤ := by
      refine eq_top_iff.2 fun x _ => mem_zsupp.2 fun i hi => absurd (Finset.mem_univ i) hi
    rw [← rdim_top, ← h3, rdim_zsupp Finset.univ_nonempty, Finset.card_univ, ZMod.card]
    unfold Lm
    push_cast [Nat.cast_sub h1]
    ring
  · change rdim (zsupp K _) = _
    rw [rdim_zsupp nP, hP]; push_cast; ring
  · change rdim (zsupp K _) = _
    rw [rdim_zsupp nS, card_seedI hm]; push_cast; ring
  · change rdim (zsupp K _ ⊔ (zsupp K _).map _) - _ = _
    rw [show ((cyc K m).M : Zsum K (ZMod (Lm m)) →ₗ[K] Zsum K (ZMod (Lm m))) = permZ K (muP m)
      from rfl, map_permZ, muP_seedI, sup_idem]
    exact sub_self _
  · change rdim (zsupp K _ ⊔ zsupp K _) - rdim (zsupp K _) = _
    rw [sup_eq_right.2 hle, sub_self]
  · change rdim (zsupp K _ ⊔ ((zsupp K _).map _).map _) - rdim (zsupp K _) = _
    rw [show ((cyc K m).T : Zsum K (ZMod (Lm m)) →ₗ[K] Zsum K (ZMod (Lm m))) = permZ K (tauP m)
      from rfl, map_permZ, map_permZ, rdim_zsupp_sup (intv_inter_nonempty hm), intv_union m hm,
      card_intv (by unfold Lm; omega), rdim_zsupp nP, hP]
    push_cast; ring
  · change rdim (zsupp K _ ⊓ (zsupp K _).map _) = _
    rw [show ((cyc K m).T : Zsum K (ZMod (Lm m)) →ₗ[K] Zsum K (ZMod (Lm m))) = permZ K (tauP m)
      from rfl, map_permZ, zsupp_inf]
    refine le_antisymm ?_ (rdim_nonneg _)
    rw [← rdim_bot (K := K) (W := Zsum K (ZMod (Lm m))), ← zsupp_singleton (K := K) (1 : ZMod (Lm m))]
    exact rdim_mono (zsupp_mono (intv_inter_tau m))

end Cycle

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
