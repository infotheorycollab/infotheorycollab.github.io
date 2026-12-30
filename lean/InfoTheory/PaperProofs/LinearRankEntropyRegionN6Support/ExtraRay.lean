import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Rays

/-!
# The low-seed corner `q_ex = (2, 1, 1, 1, 0)`

On the full function space of the cycle `ℤ/L`, `L = 2^{n+1} - 1` with `n` even, the operator
`M = (1 - T + T²) ∘ (e_i ↦ e_{2i})` is invertible over every field and satisfies `MT = T²M`.
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

variable (K : Type u) [Field K]

/-- The permutation operator `e_i ↦ e_{σ i}` on all functions. -/
def permF {ι : Type} (σ : Equiv.Perm ι) : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.funCongrLeft K K σ.symm

@[simp] theorem permF_apply {ι : Type} (σ : Equiv.Perm ι) (x : ι → K) (i : ι) :
    permF K σ x i = x (σ.symm i) := rfl

theorem permF_single {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) (i : ι) (c : K) :
    permF K σ (Pi.single i c) = Pi.single (σ i) c := by
  funext j
  rw [permF_apply]
  by_cases h : j = σ i
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'; exact h (by rw [← h']; simp)

theorem map_permF {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (I : Finset ι) :
    (fsupp K I).map (permF K σ).toLinearMap = fsupp K (I.image σ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_fsupp.2 fun i hi => mem_fsupp.1 hy _ fun h => hi ?_
    exact Finset.mem_image.2 ⟨_, h, by simp⟩
  · intro hx
    refine ⟨(permF K σ).symm x, mem_fsupp.2 fun i hi => ?_, by simp⟩
    refine mem_fsupp.1 hx (σ i) fun h => hi ?_
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
    rwa [← σ.injective hji]

theorem fsupp_le_of_single {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι}
    {Q : Submodule K (ι → K)} (h : ∀ i ∈ I, Pi.single i (1 : K) ∈ Q) : fsupp K I ≤ Q := by
  intro x hx
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ I
  · have : (Pi.single i (x i) : ι → K) = x i • Pi.single i (1 : K) := by
      rw [← Pi.single_smul]; simp
    rw [this]; exact Q.smul_mem _ (h i hi)
  · rw [mem_fsupp.1 hx i hi, Pi.single_zero]; exact Q.zero_mem

theorem single_mem_fsupp {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι} {i : ι} (h : i ∈ I)
    (c : K) : Pi.single i c ∈ fsupp K I :=
  mem_fsupp.2 fun j hj => Pi.single_eq_of_ne (fun e => hj (by rwa [e])) _

variable (n : ℕ)

/-- `1 - T + T²`. -/
def uOp : (ZMod (Lm n) → K) →ₗ[K] (ZMod (Lm n) → K) :=
  LinearMap.id - (permF K (tauP n)).toLinearMap
    + (permF K (tauP n)).toLinearMap ∘ₗ (permF K (tauP n)).toLinearMap

theorem tau_symm_apply (x : ZMod (Lm n)) :
    (tauP n).symm x = x - (((2 ^ n - 1 : ℕ) : ZMod (Lm n)) + 1) := by
  rw [Equiv.symm_apply_eq]
  change x = x - (((2 ^ n - 1 : ℕ) : ZMod (Lm n)) + 1) + (((2 ^ n - 1 : ℕ) : ZMod (Lm n)) + 1)
  ring

theorem tau_tau_symm (x : ZMod (Lm n)) : (tauP n).symm ((tauP n).symm x) = x - 1 := by
  rw [tau_symm_apply, tau_symm_apply]; linear_combination -Lm_zero n

/-- `1 - T + T²` is injective over every field when `n` is even. -/
theorem uOp_injective (hn : Even n) : Function.Injective (uOp K n) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h1 (i : ZMod (Lm n)) : y i = y ((tauP n).symm i) - y ((tauP n).symm ((tauP n).symm i)) := by
    have h := congrFun hy i
    change y i - y ((tauP n).symm i) + y ((tauP n).symm ((tauP n).symm i)) = 0 at h
    linear_combination h
  -- `y` is invariant under translation by `3`
  have h3 (i : ZMod (Lm n)) : y i = y (i - 3) := by
    set t := (tauP n).symm
    have a1 := h1 i; have a2 := h1 (t i); have a3 := h1 (t (t (t i))); have a4 := h1 (t (t (t (t i))))
    have e : t (t (t (t (t (t i))))) = i - 3 := by
      rw [tau_tau_symm, tau_tau_symm, tau_tau_symm]; ring
    rw [← e]
    linear_combination a1 + a2 - a3 - a4
  have h3' (r : ℕ) (i : ZMod (Lm n)) : y i = y (i - (3 * r : ℕ)) := by
    induction r with
    | zero => simp
    | succ r ih => rw [ih, h3]; congr 1; push_cast; ring
  -- `3` is invertible, since `L ≡ 1 mod 3`
  obtain ⟨r, hr⟩ : ∃ r, Lm n = 3 * r + 1 := by
    obtain ⟨k, rfl⟩ := hn
    have : (2 ^ (k + k)) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]; simp
    have h1 : 1 ≤ 2 ^ (k + k) := Nat.one_le_two_pow
    exact ⟨Lm (k + k) / 3, by unfold Lm; omega⟩
  have hshift (i : ZMod (Lm n)) : y i = y (i - 1) := by
    have h4 : ((3 * r : ℕ) : ZMod (Lm n)) = -1 := by
      have : ((3 * r + 1 : ℕ) : ZMod (Lm n)) = 0 := by rw [← hr]; exact ZMod.natCast_self _
      push_cast at this ⊢; linear_combination this
    have h5 := h3' r (i - 1)
    rw [h4] at h5
    rw [h5]; congr 1; ring
  have hconst (r : ℕ) (i : ZMod (Lm n)) : y i = y (i - r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [ih, hshift]; congr 1; push_cast; ring
  have hc (i : ZMod (Lm n)) : y i = y 0 := by
    have := hconst (ZMod.val i) i
    rwa [ZMod.natCast_val, ZMod.cast_id, sub_self] at this
  funext i
  have := h1 i
  rw [hc i, hc ((tauP n).symm i), hc ((tauP n).symm ((tauP n).symm i)), sub_self] at this
  rw [hc i, this]; rfl

/-- The operator `M = (1 - T + T²) ∘ D₂`. -/
noncomputable def mEx (hn : Even n) : (ZMod (Lm n) → K) ≃ₗ[K] (ZMod (Lm n) → K) :=
  (permF K (muP n)).trans (LinearEquiv.ofInjectiveEndo (uOp K n) (uOp_injective K n hn))

theorem mEx_apply (hn : Even n) (x : ZMod (Lm n) → K) : mEx K n hn x = uOp K n (permF K (muP n) x) :=
  rfl

theorem mEx_single (hn : Even n) (i : ZMod (Lm n)) :
    mEx K n hn (Pi.single i 1) = Pi.single (2 * i) 1
      - Pi.single (2 * i + (((2 ^ n - 1 : ℕ) : ZMod (Lm n)) + 1)) 1 + Pi.single (2 * i + 1) 1 := by
  have h2 : tauP n (tauP n (2 * i)) = 2 * i + 1 := by
    exact tau_tau n _
  rw [mEx_apply, permF_single]
  change Pi.single (2 * i) 1 - permF K (tauP n) (Pi.single (2 * i) 1)
    + permF K (tauP n) (permF K (tauP n) (Pi.single (2 * i) 1)) = _
  rw [permF_single, permF_single, h2]
  rfl

theorem muTau (i : ZMod (Lm n)) : (tauP n).symm ((muP n).symm i) =
    (muP n).symm ((tauP n).symm ((tauP n).symm i)) := by
  apply (muP n).injective; apply (tauP n).injective; apply (tauP n).injective
  simp only [Equiv.apply_symm_apply]
  obtain ⟨j, rfl⟩ : ∃ j, i = (muP n) ((tauP n) j) := ⟨(tauP n).symm ((muP n).symm i), by simp⟩
  simp only [Equiv.symm_apply_apply]
  change 2 * j + (_ + 1) + (_ + 1) = 2 * (j + (_ + 1))
  ring

/-- The configuration behind `q_ex`. -/
noncomputable def qx (hn : Even n) : Config K (ZMod (Lm n) → K) where
  T := permF K (tauP n)
  M := mEx K n hn
  seed := fsupp K (intv n (2 ^ n - 1))
  parity := fsupp K (intv n (2 ^ n - 1))

theorem qx_defB (hn : Even n) : (qx K n hn).defB = 0 := by
  have : (qx K n hn).bsOp = 0 := by
    refine LinearMap.ext fun x => funext fun i => ?_
    change ((permF K (tauP n) x) ((muP n).symm i) - (permF K (tauP n) x) ((muP n).symm ((tauP n).symm i))
        + (permF K (tauP n) x) ((muP n).symm ((tauP n).symm ((tauP n).symm i))))
      - (x ((muP n).symm ((tauP n).symm ((tauP n).symm i)))
        - x ((muP n).symm ((tauP n).symm ((tauP n).symm ((tauP n).symm i))))
        + x ((muP n).symm ((tauP n).symm ((tauP n).symm ((tauP n).symm ((tauP n).symm i)))))) = 0
    simp only [permF_apply, muTau]
    ring
  rw [Config.defB, this, LinearMap.range_zero, rdim_bot]

theorem natCast_Lm_add (k : ℕ) : ((k + Lm n : ℕ) : ZMod (Lm n)) = k := by
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Values: `(2N+1, N, N, a, 1)` with `N - 1 ≤ a`, `N = 2^n - 1`, and `b = c = e = 0`. -/
theorem qx_values (hn : Even n) (hn2 : 2 ≤ n) :
    (finrank K (ZMod (Lm n) → K) : ℝ) = 2 * (2 ^ n - 1) + 1 ∧ (qx K n hn).pdim = 2 ^ n - 1 ∧
      (qx K n hn).sdim = 2 ^ n - 1 ∧ 2 ^ n - 2 ≤ (qx K n hn).defA ∧ (qx K n hn).defC = 0 ∧
      (qx K n hn).defD = 1 ∧ (qx K n hn).defE = 0 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨h, hh⟩ : ∃ h, 2 ^ n - 1 = 2 * h + 1 ∧ 1 ≤ h := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact ⟨2 * 2 ^ k - 1, by rw [pow_add]; omega, by omega⟩
  have hL : Lm n = 4 * h + 3 := by unfold Lm; omega
  have hNr : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 := by push_cast [Nat.cast_sub h1]; ring
  have hcard : (intv n (2 ^ n - 1)).card = 2 ^ n - 1 := card_intv (by unfold Lm; omega)
  have hP : rdim (fsupp K (intv n (2 ^ n - 1))) = 2 ^ n - 1 := by rw [rdim_fsupp, hcard, hNr]
  have h0 := Lm_zero n
  have fs_inf (I J : Finset (ZMod (Lm n))) : fsupp K I ⊓ fsupp K J = fsupp K (I ∩ J) := by
    ext x
    simp only [Submodule.mem_inf, mem_fsupp, Finset.mem_inter, not_and_or]
    exact ⟨fun ⟨h1, h2⟩ i hi => hi.elim (h1 i) (h2 i),
      fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩⟩
  refine ⟨?_, hP, hP, ?_, ?_, ?_, ?_⟩
  · rw [Module.finrank_pi, ZMod.card]; unfold Lm; push_cast [Nat.cast_sub h1]; ring
  · -- the span of the seed and its image contains all but two basis vectors
    set Q := (qx K n hn).seed ⊔ (qx K n hn).mu (qx K n hn).seed with hQ
    have cst (k : ℕ) : ((k + 1 : ℕ) : ZMod (Lm n)) ∈ intv n (2 ^ n - 1) ∨ 2 ^ n - 1 ≤ k := by
      by_cases hk : k < 2 ^ n - 1
      · exact Or.inl (Finset.mem_image.2 ⟨k, by simpa using hk, rfl⟩)
      · exact Or.inr (by omega)
    have low {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * h + 1) :
        (Pi.single (k : ZMod (Lm n)) (1 : K) : ZMod (Lm n) → K) ∈ (qx K n hn).seed := by
      refine single_mem_fsupp K (Finset.mem_image.2 ⟨k - 1, by simp; omega, ?_⟩) 1
      rw [Nat.sub_add_cancel hk1]
    have img {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 2 * h + 1) :
        (Pi.single ((2 * i : ℕ) : ZMod (Lm n)) (1 : K) : ZMod (Lm n) → K)
          - Pi.single ((2 * i + 2 * h + 2 : ℕ) : ZMod (Lm n)) 1
          + Pi.single ((2 * i + 1 : ℕ) : ZMod (Lm n)) 1 ∈ Q := by
      have h5 : mEx K n hn (Pi.single (i : ZMod (Lm n)) 1) ∈ Q :=
        Submodule.mem_sup_right (Submodule.mem_map_of_mem (low hi1 hi))
      rw [mEx_single, hh.1] at h5
      convert h5 using 4 <;> · push_cast; ring_nf
    have hi1 {j : ℕ} (h6 : h + 2 ≤ j) (h7 : j ≤ 2 * h + 1) :
        (Pi.single ((2 * j : ℕ) : ZMod (Lm n)) (1 : K) : ZMod (Lm n) → K) ∈ Q := by
      have h8 := img (i := j - (h + 1)) (by omega) (by omega)
      have h9 : (Pi.single ((2 * (j - (h + 1)) : ℕ) : ZMod (Lm n)) (1 : K) : _ → K) ∈ Q :=
        Submodule.mem_sup_left (low (by omega) (by omega))
      have h10 : (Pi.single ((2 * (j - (h + 1)) + 1 : ℕ) : ZMod (Lm n)) (1 : K) : _ → K) ∈ Q :=
        Submodule.mem_sup_left (low (by omega) (by omega))
      rw [show 2 * (j - (h + 1)) + 2 * h + 2 = 2 * j by omega] at h8
      have := Q.sub_mem (Q.add_mem h9 h10) h8
      convert this using 1; abel
    have hi2 {j : ℕ} (h6 : h + 2 ≤ j) (h7 : j ≤ 2 * h + 1) :
        (Pi.single ((2 * j + 1 : ℕ) : ZMod (Lm n)) (1 : K) : ZMod (Lm n) → K) ∈ Q := by
      have h8 := img (i := j) (by omega) h7
      have h9 : (Pi.single ((2 * j + 2 * h + 2 : ℕ) : ZMod (Lm n)) (1 : K) : _ → K) ∈ Q := by
        rw [show 2 * j + 2 * h + 2 = (2 * j - (2 * h + 1)) + Lm n by omega, natCast_Lm_add]
        exact Submodule.mem_sup_left (low (by omega) (by omega))
      have := Q.sub_mem (Q.add_mem h8 h9) (hi1 h6 h7)
      convert this using 1; abel
    let X : Finset (ZMod (Lm n)) := ((Finset.Icc 1 (4 * h + 3)) \ {2 * h + 2, 2 * h + 3}).image
      fun k : ℕ => (k : ZMod (Lm n))
    have hXcard : X.card = 4 * h + 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_sdiff_of_subset]
        · rw [Finset.card_pair (by omega)]; simp
        · intro x hx; simp at hx ⊢; omega
      · intro a ha b hb hab
        have ha' : 1 ≤ a ∧ a ≤ 4 * h + 3 := by simp at ha; omega
        have hb' : 1 ≤ b ∧ b ≤ 4 * h + 3 := by simp at hb; omega
        have h11 : ((a - 1 : ℕ) : ZMod (Lm n)) = ((b - 1 : ℕ) : ZMod (Lm n)) := by
          push_cast [Nat.cast_sub ha'.1, Nat.cast_sub hb'.1]
          simp only at hab; rw [hab]
        have := cast_inj_of_lt (by omega) (by omega) h11
        omega
    have hX : fsupp K X ≤ Q := by
      refine fsupp_le_of_single K fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have hk' : 1 ≤ k ∧ k ≤ 4 * h + 3 ∧ k ≠ 2 * h + 2 ∧ k ≠ 2 * h + 3 := by
        simp at hk; omega
      by_cases hk1 : k ≤ 2 * h + 1
      · exact Submodule.mem_sup_left (low hk'.1 hk1)
      · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · exact hi1 (by omega) (by omega)
        · exact hi2 (by omega) (by omega)
    have h12 := rdim_mono hX
    rw [rdim_fsupp, hXcard] at h12
    have h13 : (2 : ℝ) ^ n - 1 = 2 * h + 1 := by rw [← hNr, hh.1]; push_cast; ring
    change 2 ^ n - 2 ≤ rdim Q - rdim (fsupp K (intv n (2 ^ n - 1)))
    rw [hP]
    push_cast at h12
    linarith
  · change rdim (fsupp K _ ⊔ fsupp K _) - rdim (fsupp K _) = 0
    rw [sup_idem, sub_self]
  · -- `T²𝒫` adds the residue `N + 1`
    have hs (x : ZMod (Lm n)) : tauP n (tauP n x) = x + 1 := by
      exact tau_tau n x
    have hU : intv n (2 ^ n - 1) ∪ ((intv n (2 ^ n - 1)).image (tauP n)).image (tauP n)
        = intv n (2 ^ n) := by
      ext x
      simp only [Finset.mem_union, intv, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨k + 1, by omega, by rw [hs]; push_cast; ring⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h' : k < 2 ^ n - 1
        · exact Or.inl ⟨k, h', rfl⟩
        · refine Or.inr ⟨_, ⟨_, ⟨k - 1, by omega, rfl⟩, rfl⟩, ?_⟩
          rw [hs]
          have : k = k - 1 + 1 := by omega
          conv_rhs => rw [this]
          push_cast; ring
    change rdim (fsupp K _ ⊔ ((fsupp K _).map (permF K (tauP n)).toLinearMap).map
      (permF K (tauP n)).toLinearMap) - rdim (fsupp K _) = 1
    rw [map_permF, map_permF]
    have h14 := rdim_sup_add_inf (fsupp K (intv n (2 ^ n - 1)))
      (fsupp K (((intv n (2 ^ n - 1)).image (tauP n)).image (tauP n)))
    rw [fs_inf, rdim_fsupp, rdim_fsupp, rdim_fsupp] at h14
    have h15 := Finset.card_union_add_card_inter (intv n (2 ^ n - 1))
      (((intv n (2 ^ n - 1)).image (tauP n)).image (tauP n))
    rw [hU, card_intv (by unfold Lm; omega)] at h15
    have h16 : (2 : ℝ) ^ n + (intv n (2 ^ n - 1) ∩
        ((intv n (2 ^ n - 1)).image (tauP n)).image (tauP n)).card =
        (intv n (2 ^ n - 1)).card + (((intv n (2 ^ n - 1)).image (tauP n)).image (tauP n)).card := by
      exact_mod_cast h15
    rw [hP]; linarith
  · -- `T𝒫` is disjoint from `𝒫`
    change rdim (fsupp K _ ⊓ (fsupp K _).map (permF K (tauP n)).toLinearMap) = 0
    rw [map_permF, fs_inf, rdim_fsupp]
    have : intv n (2 ^ n - 1) ∩ (intv n (2 ^ n - 1)).image (tauP n) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx2
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have ha' : a < 2 ^ n - 1 := by simpa using ha
      have hb' : b < 2 ^ n - 1 := by simpa using hb
      have h3 : ((b + (2 ^ n - 1) + 1 : ℕ) : ZMod (Lm n)) = (a : ℕ) := by
        change ((b + 1 : ℕ) : ZMod (Lm n)) + (((2 ^ n - 1 : ℕ) : ZMod (Lm n)) + 1) = _ at hyx
        push_cast at hyx ⊢
        linear_combination hyx
      have := cast_inj_of_lt (by unfold Lm; omega) (by unfold Lm; omega) h3
      omega
    rw [this]; simp

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
