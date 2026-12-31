import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.CoordConverse
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.CharAndCard

/-!
# Theorem 4 (`thm:small-s`): Small-`s` Necessary Folding Lower Bounds at Linear Field Size

Formalizes Theorem 4 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
1. Part 1 (`s = 1` plain RS fails strictly below `Φ_{2,2}(R) = 1/2 - R`):
   - Characteristic 2 (`0 < R < 1/3`): miss fraction `≤ 1/2 - 3/2 * R + O(1/n)` at `q = Θ_R(n)`.
   - Odd characteristic (`0 < R < 2/9`): miss fraction `≤ 1/2 - 5/4 * R + O(1/n)` at `q = Θ_R(n)`.
2. Part 2 (`s = 2` fails strictly below `Φ_{2,3}`, `Φ_{3,2}`, and `Φ_{2,a}` for `a ≥ 3`):
   - Subfield-coset quadratic folding polynomials `P_c(Y) = (Y + c)(Y + wc)` over `F_{2^{rt}}`
     (`q = Θ_{R,a}(n)`), cycle packing of disjoint adjacent coset pairs, and balanced schedules:
     - `(2, 3)` for `0 < R < 1/8`: radius `3/4 - 2R + O(1/n) = Φ_{2,3}(R) - 7/8 * R + O(1/n)`.
     - `(3, 2)` for `0 < R < 3/29`: radius `2/3 - 16/9 * R + O(1/n) = Φ_{3,2}(R) - 4/9 * R + O(1/n)`.
     - `(2, a)` (`a ≥ 3`, `M = 2^a`) for `0 < R < 1/M`: radius `1 - 2/M - 2R + O(1/n) < Φ_{2,a}(R)`.
   - Scalar-coordinate projection from `s = 2` (length `n`) to `s = 1` (length `2n`, unchanged rate `R`,
     no larger miss fraction), proving `s ≥ 3` is necessary in all three cases.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module Polynomial

/-! ### 1. Reusable Cyclic-Filling and Scalar-Projection Lemmas -/

section CommonHelpers

/-- **Cyclic Filling Lemma**: Given `M` distinct messages `msgs : Fin M → Polynomial F`, a valid
FRS code `FRS_{q, γ, s}[n, k]` with `∀ m, msgs m ∈ degreeLT F k`, a subset `B_struct : Finset (Fin n)`
of "structured" blocks with given lists `S_struct : Fin n → Finset (Fin s → F)` (`|S_struct i| ≤ ℓ`),
and extra hit demands `extra : Fin M → ℕ` satisfying `∀ m, extra m ≤ n - B_struct.card` and
`∑ m, extra m ≤ ℓ * (n - B_struct.card)`, we can extend `S_struct` to all `Fin n` with lists of
size `≤ ℓ` so that every message `msgs m` receives at least
`structHits m + extra m` hits, where `structHits m = |{i ∈ B_struct | frsCodeword γ α (msgs m) i ∈ S_struct i}|`. -/
lemma cyclic_fill_exists {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s n ℓ M : ℕ} {γ : F} {α : Fin n → F}
    (msgs : Fin M → Polynomial F)
    (B_struct : Finset (Fin n)) (S_struct : Fin n → Finset (Fin s → F))
    (hS_struct : ∀ i ∈ B_struct, (S_struct i).card ≤ ℓ)
    (extra : Fin M → ℕ)
    (hextra_le : ∀ m : Fin M, extra m ≤ n - B_struct.card)
    (hextra_sum : ∑ m : Fin M, extra m ≤ ℓ * (n - B_struct.card)) :
    ∃ S : Fin n → Finset (Fin s → F),
      (∀ i, (S i).card ≤ ℓ) ∧
      ∀ m : Fin M,
        (B_struct.filter fun i => frsCodeword γ α (msgs m) i ∈ S_struct i).card + extra m ≤
        frsHitCount (frsCodeword γ α (msgs m)) S := by
  classical
  let B_rem : Finset (Fin n) := Finset.univ \ B_struct
  have hrem_card : B_rem.card = n - B_struct.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let r := B_rem.card
  -- Order B_rem via an equivalence e : Fin r ≃ B_rem
  let e : Fin r ≃ {i : Fin n // i ∈ B_rem} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  -- Prefix sums of extra
  let pref : Fin M → ℕ := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < m.val), extra j
  -- For each block t : Fin r, collect all messages m whose interval [pref m, pref m + extra m)
  -- contains a slot congruent to t.val mod r!
  let assignedMsgs : Fin r → Finset (Fin M) := fun t =>
    Finset.univ.filter fun m : Fin M =>
      ∃ u : ℕ, u < extra m ∧ (pref m + u) % r = t.val
  have hassigned_card : ∀ t : Fin r, (assignedMsgs t).card ≤ ℓ := by
    intro t
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ t))
    -- Map each m ∈ assignedMsgs t to the quotient (pref m + u) / r ∈ Fin ℓ (injective since intervals are disjoint!)
    have hex_slot : ∀ m ∈ assignedMsgs t, ∃ q : ℕ, q < ℓ ∧ pref m ≤ q * r + t.val ∧ q * r + t.val < pref m + extra m := by
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨u, hu, hmod⟩
      refine ⟨(pref m + u) / r, ?_, ?_, ?_⟩
      · have htot : pref m + extra m ≤ ∑ j : Fin M, extra j := by
          have hsub : insert m (Finset.univ.filter fun j : Fin M => j.val < m.val) ⊆ Finset.univ := Finset.subset_univ _
          have hnm : m ∉ Finset.univ.filter (fun j : Fin M => j.val < m.val) := by simp
          have hsum := Finset.sum_le_sum_of_subset hsub (f := extra)
          rw [Finset.sum_insert hnm] at hsum
          dsimp only [pref]; omega
        have hlt : pref m + u < ℓ * r := by
          have hr_eq : r = n - B_struct.card := hrem_card
          rw [hr_eq]; omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      · have := Nat.div_add_mod (pref m + u) r; rw [hmod, mul_comm] at this; omega
      · have := Nat.div_add_mod (pref m + u) r; rw [hmod, mul_comm] at this; omega
    -- Choose q(m) for each m ∈ assignedMsgs t
    let qOf : Fin M → ℕ := fun m =>
      if hm : m ∈ assignedMsgs t then (hex_slot m hm).choose else 0
    have hq_inj : Set.InjOn qOf (↑(assignedMsgs t) : Set (Fin M)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁' : m₁ ∈ assignedMsgs t := Finset.mem_coe.mp hm₁
      have hm₂' : m₂ ∈ assignedMsgs t := Finset.mem_coe.mp hm₂
      have h1 := (hex_slot m₁ hm₁').choose_spec
      have h2 := (hex_slot m₂ hm₂').choose_spec
      have hqeq : (hex_slot m₁ hm₁').choose = (hex_slot m₂ hm₂').choose := by
        simpa [qOf, hm₁', hm₂'] using heq
      rw [← hqeq] at h2
      -- Disjoint intervals [pref m₁, pref m₁ + extra m₁) and [pref m₂, pref m₂ + extra m₂) cannot both contain q*r + t!
      by_contra hne
      have hord : m₁.val < m₂.val ∨ m₂.val < m₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hpref_le : ∀ a b : Fin M, a.val < b.val → pref a + extra a ≤ pref b := by
        intro a b hab
        have hsub : insert a (Finset.univ.filter fun j : Fin M => j.val < a.val) ⊆
            Finset.univ.filter fun j : Fin M => j.val < b.val := by
          intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj').2 hab⟩
        have hna : a ∉ Finset.univ.filter (fun j : Fin M => j.val < a.val) := by simp
        have := Finset.sum_le_sum_of_subset hsub (f := extra)
        rw [Finset.sum_insert hna] at this; dsimp only [pref]; omega
      rcases hord with h12 | h21
      · have := hpref_le m₁ m₂ h12; omega
      · have := hpref_le m₂ m₁ h21; omega
    have hq_im : (assignedMsgs t).image qOf ⊆ Finset.range ℓ := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
      rw [Finset.mem_range]; simp only [qOf, dif_pos hm]; exact (hex_slot m hm).choose_spec.1
    calc (assignedMsgs t).card = ((assignedMsgs t).image qOf).card := (Finset.card_image_of_injOn hq_inj).symm
      _ ≤ (Finset.range ℓ).card := Finset.card_le_card hq_im
      _ = ℓ := Finset.card_range ℓ
  -- Define S i: S_struct i on B_struct, and {frsCodeword γ α (msgs m) i | m ∈ assignedMsgs (e.symm ⟨i, _⟩)} on B_rem
  let S : Fin n → Finset (Fin s → F) := fun i =>
    if hi : i ∈ B_struct then S_struct i
    else (assignedMsgs (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).image
      (fun m => frsCodeword γ α (msgs m) i)
  refine ⟨S, ?_, ?_⟩
  · intro i; dsimp only [S]; split_ifs with hi
    · exact hS_struct i hi
    · exact le_trans Finset.card_image_le (hassigned_card _)
  · intro m
    -- Partition hits of msgs m into B_struct and B_rem
    have hdisj : Disjoint (B_struct.filter fun i => frsCodeword γ α (msgs m) i ∈ S i)
        (B_rem.filter fun i => frsCodeword γ α (msgs m) i ∈ S i) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
    have hunion : (B_struct.filter fun i => frsCodeword γ α (msgs m) i ∈ S i) ∪
        (B_rem.filter fun i => frsCodeword γ α (msgs m) i ∈ S i) ⊆
        Finset.univ.filter fun i => frsCodeword γ α (msgs m) i ∈ S i := by
      intro i hi; rcases Finset.mem_union.mp hi with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
    have hstruct_eq : (B_struct.filter fun i => frsCodeword γ α (msgs m) i ∈ S i) =
        (B_struct.filter fun i => frsCodeword γ α (msgs m) i ∈ S_struct i) := by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hi, hs⟩ => ⟨hi, by simpa [S, hi] using hs⟩, fun ⟨hi, hs⟩ => ⟨hi, by simpa [S, hi] using hs⟩⟩
    have hrem_lb : extra m ≤ (B_rem.filter fun i => frsCodeword γ α (msgs m) i ∈ S i).card := by
      by_cases hm0 : extra m = 0
      · omega
      have hr_pos : 0 < r := by have := hextra_le m; omega
      let f : Fin (extra m) → Fin n := fun u => (e ⟨(pref m + u.val) % r, Nat.mod_lt _ hr_pos⟩).val
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ heq
        have heq' : (⟨(pref m + u₁.val) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) =
            ⟨(pref m + u₂.val) % r, Nat.mod_lt _ hr_pos⟩ := e.injective (Subtype.ext heq)
        have hmod : (pref m + u₁.val) % r = (pref m + u₂.val) % r := congrArg Fin.val heq'
        have hr_eq : r = n - B_struct.card := hrem_card
        have hu1 : u₁.val < r := by have := u₁.isLt; have := hextra_le m; omega
        have hu2 : u₂.val < r := by have := u₂.isLt; have := hextra_le m; omega
        -- Since |u₁ - u₂| < r and (pref m + u₁) ≡ (pref m + u₂) (mod r), u₁ = u₂!
        have hnat : u₁.val = u₂.val := by
          rcases lt_trichotomy u₁.val u₂.val with h | h | h
          · exfalso
            have hdvd : r ∣ (pref m + u₂.val) - (pref m + u₁.val) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hmod
            have hsub : (pref m + u₂.val) - (pref m + u₁.val) = u₂.val - u₁.val := by omega
            rw [hsub] at hdvd
            have := Nat.le_of_dvd (by omega) hdvd; omega
          · exact h
          · exfalso
            have hdvd : r ∣ (pref m + u₁.val) - (pref m + u₂.val) :=
              (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
            have hsub : (pref m + u₁.val) - (pref m + u₂.val) = u₁.val - u₂.val := by omega
            rw [hsub] at hdvd
            have := Nat.le_of_dvd (by omega) hdvd; omega
        exact Fin.ext hnat
      have hf_mem : Finset.univ.image f ⊆ B_rem.filter fun i => frsCodeword γ α (msgs m) i ∈ S i := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
        have hrem_i : f u ∈ B_rem := (e ⟨(pref m + u.val) % r, Nat.mod_lt _ hr_pos⟩).property
        have hnot_s : f u ∉ B_struct := (Finset.mem_sdiff.mp hrem_i).2
        refine Finset.mem_filter.mpr ⟨hrem_i, ?_⟩
        dsimp only [S]; rw [dif_neg hnot_s]
        refine Finset.mem_image_of_mem _ ?_
        have hsymm : e.symm ⟨f u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_s⟩⟩ =
            ⟨(pref m + u.val) % r, Nat.mod_lt _ hr_pos⟩ := e.symm_apply_apply _
        rw [hsymm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val, u.isLt, rfl⟩
      calc extra m = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
        _ ≤ _ := Finset.card_le_card hf_mem
    unfold frsHitCount
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hstruct_eq] at hle
    omega

/-- **Scalar-Coordinate Projection (Theorem 4, Part 2 final sentence)**:
Any `s = 2` list-recovery counterexample on `FRS_{q, γ, 2}[n, k]` projects onto its `2n` scalar
coordinates to give an `s = 1` plain Reed–Solomon counterexample on `FRS_{q, γ, 1}[2n, k]` with
unchanged rate `k / (2n)` and no larger miss fraction `ρ`. -/
theorem s2_to_s1_projection {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ L : ℕ} {γ : F} {α : Fin n → F} {ρ : ℝ}
    (hvalid : ValidFRS F 2 n k γ α)
    (hfail : ¬ IsFRSListRecoverable F 2 n k γ α ρ ℓ L) :
    ∃ α' : Fin (2 * n) → F,
      ValidFRS F 1 (2 * n) k γ α' ∧
      ¬ IsFRSListRecoverable F 1 (2 * n) k γ α' ρ ℓ L := by
  classical
  -- Map i : Fin (2 * n) to α'(i) = γ^(i.val % 2) * α ⟨i.val / 2, _⟩
  let α' : Fin (2 * n) → F := fun i => γ ^ (i.val % 2) * α ⟨i.val / 2, by omega⟩
  have hvalid' : ValidFRS F 1 (2 * n) k γ α' := {
    hs := le_rfl
    hn := by have := hvalid.hn; omega
    hk_pos := hvalid.hk_pos
    hk_le := by have := hvalid.hk_le; omega
    hq := by have := hvalid.hq; omega
    hγ_ne := hvalid.hγ_ne
    hγ_gen := hvalid.hγ_gen
    hα_ne := fun i => mul_ne_zero (pow_ne_zero _ hvalid.hγ_ne) (hvalid.hα_ne _)
    hdistinct := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
      have hj1 : j₁ = 0 := Fin.ext (by omega)
      have hj2 : j₂ = 0 := Fin.ext (by omega)
      subst hj1; subst hj2
      simp only [Fin.val_zero, pow_zero, one_mul, α'] at h
      have hp := hvalid.hdistinct (a₁ := (⟨i₁.val / 2, by omega⟩, ⟨i₁.val % 2, by omega⟩))
        (a₂ := (⟨i₂.val / 2, by omega⟩, ⟨i₂.val % 2, by omega⟩)) h
      have hdiv : i₁.val / 2 = i₂.val / 2 := congrArg (fun p => p.1.val) hp
      have hmod : i₁.val % 2 = i₂.val % 2 := congrArg (fun p => p.2.val) hp
      have heq_i : i₁ = i₂ := Fin.ext (by omega)
      exact Prod.ext heq_i rfl
  }
  refine ⟨α', hvalid', ?_⟩
  unfold IsFRSListRecoverable at hfail ⊢
  push Not at hfail ⊢
  rcases hfail with ⟨S, hS, Mset, hMdeg, hMmiss, hMgt⟩
  -- Project each pair-list S_i ⊆ F^2 onto its two scalar coordinates
  let S' : Fin (2 * n) → Finset (Fin 1 → F) := fun idx =>
    (S ⟨idx.val / 2, by omega⟩).image (fun y _ => y ⟨idx.val % 2, by omega⟩)
  refine ⟨S', fun idx => le_trans Finset.card_image_le (hS _), Mset, hMdeg, ?_, hMgt⟩
  intro f hf
  -- Every block i missed by f in S' corresponds to a block i/2 missed by f in S (at most 2 scalar coords per missed folded block!)
  have hmiss_le : frsMissCount (frsCodeword (s := 1) γ α' f) S' ≤
      2 * frsMissCount (frsCodeword (s := 2) γ α f) S := by
    unfold frsMissCount
    let M2 := Finset.univ.filter fun i : Fin n => frsCodeword (s := 2) γ α f i ∉ S i
    let M1 := Finset.univ.filter fun idx : Fin (2 * n) => frsCodeword (s := 1) γ α' f idx ∉ S' idx
    let pair : Fin n → Finset (Fin (2 * n)) := fun i =>
      {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
    have hsub : M1 ⊆ M2.biUnion pair := by
      intro idx hidx
      have hnot : frsCodeword (s := 1) γ α' f idx ∉ S' idx := (Finset.mem_filter.mp hidx).2
      let i : Fin n := ⟨idx.val / 2, by omega⟩
      have hiM2 : i ∈ M2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hhit => hnot ?_⟩
        refine Finset.mem_image.mpr ⟨frsCodeword (s := 2) γ α f i, hhit, ?_⟩
        funext j; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        simp [frsCodeword, α', i]
      refine Finset.mem_biUnion.mpr ⟨i, hiM2, ?_⟩
      by_cases hmod : idx.val % 2 = 0
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [i]; omega)))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp [i]; omega)))
    calc M1.card ≤ (M2.biUnion pair).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ M2, (pair i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ M2, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * M2.card := by simp [mul_comm]
  have hf_miss := hMmiss f hf
  have hle_r : (frsMissCount (frsCodeword (s := 1) γ α' f) S' : ℝ) ≤
      2 * (frsMissCount (frsCodeword (s := 2) γ α f) S : ℝ) := by exact_mod_cast hmiss_le
  push_cast; linarith

/-- Existence of a generator `γ` of `Fˣ` with `orderOf (γ : F) = |F| - 1` for any finite field `F`. -/
lemma exists_prim_root (F : Type*) [Field F] [Fintype F] :
    ∃ γ : F, γ ≠ 0 ∧ orderOf γ = Fintype.card F - 1 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(u : F), u.ne_zero, ?_⟩
  have h1 : orderOf u = Fintype.card Fˣ := by
    rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hu
  have h2 : orderOf (u : F) = orderOf u := by
    rw [orderOf_eq_orderOf_iff]
    intro k
    rw [← Units.val_pow_eq_pow_val]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  rw [h2, h1, Fintype.card_units]

/-- Divisibility `p^r - 1 ∣ p^(r * t) - 1` for all `p, r, t`. -/
lemma pow_sub_one_dvd_pow_mul_sub_one (p r t : ℕ) : p ^ r - 1 ∣ p ^ (r * t) - 1 := by
  rw [pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one (p ^ r) t

end CommonHelpers

/-! ### 2. Theorem 4, Part 1: `s = 1` Plain RS Fails Below `Φ_{2,2}(R) = 1/2 - R` -/

section Theorem4Part1

set_option maxHeartbeats 800000 in
/-- **Theorem 4, Part 1 (Char 2 & Odd Char)**:
For any prime `p` with `0 < R < 1/3` (if `p = 2`) or `0 < R < 2/9` (if `p` odd), there exist
constants `C_q, C_err > 0` depending only on `(p, R)` such that for every `N₀ : ℕ`, there exist
blocklength `n ≥ N₀`, finite field `F` of characteristic `p` with `|F| ≤ C_q * n`, generator `γ`,
and valid evaluation points `α : Fin n → F` such that `FRS_{q, γ, 1}[n, ⌊Rn⌋]` fails
`(ρ, 2, 3)`-list-recoverability at:
- `ρ = 1/2 - 3/2 * R + C_err / n` when `p = 2`,
- `ρ = 1/2 - 5/4 * R + C_err / n` when `p` is odd. -/
theorem theorem_small_s_part1 (p : ℕ) [hp : Fact (Nat.Prime p)] (R : ℝ)
    (hR0 : 0 < R) (hR_ub : (p = 2 ∧ R < 1 / 3) ∨ (p ≠ 2 ∧ R < 2 / 9)) :
    ∃ (C_q C_err : ℝ), 0 < C_q ∧ 0 < C_err ∧
      ∀ N₀ : ℕ, ∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (γ : F) (α : Fin n → F),
        N₀ ≤ n ∧ CharP F p ∧ (Fintype.card F : ℝ) ≤ C_q * (n : ℝ) ∧
        ValidFRS F 1 n (Nat.floor (R * (n : ℝ))) γ α ∧
        ¬ IsFRSListRecoverable F 1 n (Nat.floor (R * (n : ℝ))) γ α
          ((if p = 2 then 1 / 2 - 3 / 2 * R else 1 / 2 - 5 / 4 * R) + C_err / (n : ℝ)) 2 3 := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Choose r ≥ 2 with N_d = p^r - 1 > 1/R and N_d ≥ 7 (so N_d ≥ 8 if p ≥ 3)
  obtain ⟨r, hr2, hNd_gt⟩ : ∃ r : ℕ, 2 ≤ r ∧ (1 / R < ((p ^ r - 1 : ℕ) : ℝ)) ∧ 7 ≤ p ^ r - 1 := by
    let r := max 3 (Nat.ceil (1 / R) + 2)
    have hp_r : r < p ^ r := Nat.lt_pow_self (by omega : 1 < p)
    have hr3 : 3 ≤ r := le_max_left _ _
    have h7 : 7 ≤ p ^ r - 1 := by
      have : 2 ^ 3 ≤ p ^ r := le_trans (Nat.pow_le_pow_left hp2 3) (Nat.pow_le_pow_right (by omega) hr3)
      omega
    have hgt : 1 / R < ((p ^ r - 1 : ℕ) : ℝ) := by
      have hceil : (Nat.ceil (1 / R) : ℝ) ≥ 1 / R := Nat.le_ceil _
      have hr_ge : Nat.ceil (1 / R) + 2 ≤ r := le_max_right _ _
      have h1 : Nat.ceil (1 / R) + 1 ≤ p ^ r - 1 := by omega
      have h1r : (Nat.ceil (1 / R) : ℝ) + 1 ≤ ((p ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    exact ⟨r, by omega, hgt, h7⟩
  let N_d : ℕ := p ^ r - 1
  have hNd_ge7 : 7 ≤ N_d := hNd_gt.2
  have hNd_gt_invR : 1 / R < (N_d : ℝ) := hNd_gt.1
  refine ⟨(N_d : ℝ) * R + 2, 10, by positivity, by norm_num, fun N₀ => ?_⟩
  -- Pick t large enough that d = (p^(r*t) - 1) / N_d satisfies all asymptotic inequalities
  let D_min : ℕ := max (N₀ + 20) (max (Nat.ceil (20 / R) + 20)
    (max (Nat.ceil (20 / (R * ((N_d : ℝ) - 1 / R))) + 20)
      (max (Nat.ceil (20 / (1 - 3 * R)) + 20) (Nat.ceil (20 / (2 - 9 * R)) + 20))))
  obtain ⟨t, ht1, hd_ge⟩ : ∃ t : ℕ, 1 ≤ t ∧ D_min ≤ (p ^ (r * t) - 1) / N_d := by
    let t := max 1 (N_d * D_min + 2)
    have hpow : N_d * D_min + 1 ≤ p ^ (r * t) - 1 := by
      have h1 : r * t < p ^ (r * t) := Nat.lt_pow_self (by omega : 1 < p)
      have h2 : t ≤ r * t := Nat.le_mul_of_pos_left t (by omega)
      have h3 : N_d * D_min + 2 ≤ t := le_max_right _ _
      omega
    have hdvd : N_d ∣ p ^ (r * t) - 1 := pow_sub_one_dvd_pow_mul_sub_one p r t
    have hmul : N_d * ((p ^ (r * t) - 1) / N_d) = p ^ (r * t) - 1 := Nat.mul_div_cancel' hdvd
    refine ⟨t, le_max_left _ _, ?_⟩
    by_contra hlt; push Not at hlt
    have : N_d * ((p ^ (r * t) - 1) / N_d) + N_d ≤ N_d * D_min := by nlinarith
    omega
  -- Construct F = GaloisField p (r * t)
  have hrt_pos : 0 < r * t := Nat.mul_pos (by omega) (by omega)
  let F := GaloisField p (r * t)
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ (r * t) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (r * t) (by omega)
  have hcharF : CharP F p := inferInstance
  let q := Fintype.card F
  let d := (q - 1) / N_d
  have hdvd : N_d ∣ q - 1 := by dsimp [q]; rw [hcardF]; exact pow_sub_one_dvd_pow_mul_sub_one p r t
  have hq_eq : N_d * d = q - 1 := Nat.mul_div_cancel' hdvd
  have hd_ge' : D_min ≤ d := by dsimp [d, q]; rw [hcardF]; exact hd_ge
  let n := Nat.floor (((d + 1 : ℕ) : ℝ) / R) + 1
  let k := Nat.floor (R * (n : ℝ))
  -- Basic inequalities on d, n, k, q
  have hd_ge20 : 20 ≤ d := le_trans (le_trans (by omega : 20 ≤ N₀ + 20) (le_max_left _ _)) hd_ge'
  have hn_ge_N0 : N₀ ≤ n := by
    have hR1 : R < 1 := by rcases hR_ub with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have h1 : (d + 1 : ℝ) < ((d + 1 : ℕ) : ℝ) / R := by
      rw [lt_div_iff₀ hR0]; push_cast; nlinarith
    have h2 : d + 1 ≤ Nat.floor (((d + 1 : ℕ) : ℝ) / R) :=
      Nat.le_floor (by push_cast at h1 ⊢; linarith)
    have : N₀ + 20 ≤ d := le_trans (le_max_left _ _) hd_ge'
    dsimp [n]; omega
  have hRn_ge : ((d + 1 : ℕ) : ℝ) < R * (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((d + 1 : ℕ) : ℝ) / R)
    have h1 := mul_lt_mul_of_pos_left hlt hR0
    have heq : R * (((d + 1 : ℕ) : ℝ) / R) = ((d + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hR0)
    have hncast : (n : ℝ) = (Nat.floor (((d + 1 : ℕ) : ℝ) / R) : ℝ) + 1 := by dsimp [n]; push_cast; rfl
    rw [hncast]; linarith
  have hRn_le : R * (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) + R := by
    have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg (d + 1)) (le_of_lt hR0))
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hR0)
    have heq : R * (((d + 1 : ℕ) : ℝ) / R) = ((d + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (ne_of_gt hR0)
    have hncast : (n : ℝ) = (Nat.floor (((d + 1 : ℕ) : ℝ) / R) : ℝ) + 1 := by dsimp [n]; push_cast; rfl
    rw [hncast]; linarith
  have hk_gt_d : d < k := by
    have : d + 1 ≤ k := Nat.le_floor (le_of_lt hRn_ge)
    omega
  have hn_le_q1 : n ≤ q - 1 := by
    have hgap_pos : 0 < R * ((N_d : ℝ) - 1 / R) := mul_pos hR0 (by linarith)
    have hd_big : 20 / (R * ((N_d : ℝ) - 1 / R)) ≤ (d : ℝ) := by
      have h1 : Nat.ceil (20 / (R * ((N_d : ℝ) - 1 / R))) ≤ d :=
        le_trans (by omega : Nat.ceil (20 / (R * ((N_d : ℝ) - 1 / R))) ≤
            Nat.ceil (20 / (R * ((N_d : ℝ) - 1 / R))) + 20)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_ge')))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h20 : 20 ≤ (d : ℝ) * (R * ((N_d : ℝ) - 1 / R)) := (div_le_iff₀ hgap_pos).mp hd_big
    have hR1 : R < 1 := by rcases hR_ub with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hR_prod : (d : ℝ) * (R * ((N_d : ℝ) - 1 / R)) = R * ((N_d : ℝ) * (d : ℝ)) - (d : ℝ) := by
      field_simp [ne_of_gt hR0]
    have hRn_le_q : R * (n : ℝ) ≤ R * ((N_d : ℝ) * (d : ℝ)) := by
      have h1 : ((d + 1 : ℕ) : ℝ) + R = (d : ℝ) + 1 + R := by push_cast; ring
      linarith
    have hq1r : (n : ℝ) ≤ (N_d : ℝ) * (d : ℝ) := le_of_mul_le_mul_left hRn_le_q hR0
    have hcast : (N_d : ℝ) * (d : ℝ) = ((q - 1 : ℕ) : ℝ) := by rw [← hq_eq]; push_cast; rfl
    exact_mod_cast (by linarith : (n : ℝ) ≤ ((q - 1 : ℕ) : ℝ))
  -- Build generator γ and evaluation points α : Fin n → F
  obtain ⟨γ, hγ_ne, hγ_gen⟩ := exists_prim_root F
  have hq_pos : 1 < q := by dsimp [q]; rw [hcardF]; exact one_lt_pow₀ (by omega) (by omega)
  have hγ_inj : Function.Injective (fun j : Fin (q - 1) => γ ^ j.val) := by
    intro a b hab
    have hord : orderOf γ = q - 1 := hγ_gen
    by_contra hne
    have hlt : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt with h | h
    · have hpow1 : γ ^ (b.val - a.val) = 1 := by
        have h1 : γ ^ a.val * γ ^ (b.val - a.val) = γ ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one]; exact hab.symm
        exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) h1
      have hdvd' := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord] at hdvd'
      have := Nat.le_of_dvd (by omega) hdvd'; omega
    · have hpow1 : γ ^ (a.val - b.val) = 1 := by
        have h1 : γ ^ b.val * γ ^ (a.val - b.val) = γ ^ b.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one]; exact hab
        exact mul_left_cancel₀ (pow_ne_zero _ hγ_ne) h1
      have hdvd' := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord] at hdvd'
      have := Nat.le_of_dvd (by omega) hdvd'; omega
  -- Order the q - 1 nonzero elements as: B_0 (j ≡ 0 mod N_d), B_1 (j ≡ 1), B_2 (j ≡ 2), then the rest!
  -- Specifically, for i : Fin n, if i.val < 3 * d then α i = γ ^ ((i.val / d) + N_d * (i.val % d)),
  -- else α i = γ ^ ((3 + (i.val - 3 * d) / d) + N_d * ((i.val - 3 * d) % d))!
  -- Even simpler: α i = γ ^ ((i.val / d) + N_d * (i.val % d)) for ALL i : Fin n!
  -- Check: since n ≤ N_d * d, i.val / d < N_d and i.val % d < d, so (i.val / d) + N_d * (i.val % d) < N_d * d = q - 1
  -- and i ↦ (i.val / d) + N_d * (i.val % d) is INJECTIVE!
  let α : Fin n → F := fun i => γ ^ ((i.val / d) + N_d * (i.val % d))
  have hα_inj : Function.Injective α := by
    intro i₁ i₂ h
    have hlt1 : i₁.val / d + N_d * (i₁.val % d) < q - 1 := by
      have hi1 : i₁.val < N_d * d := lt_of_lt_of_le i₁.isLt (hq_eq ▸ hn_le_q1)
      have hdiv : i₁.val / d < N_d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi1)
      have hmod : i₁.val % d < d := Nat.mod_lt _ (by omega)
      have : N_d * (i₁.val % d) + N_d ≤ N_d * d := by nlinarith
      omega
    have hlt2 : i₂.val / d + N_d * (i₂.val % d) < q - 1 := by
      have hi2 : i₂.val < N_d * d := lt_of_lt_of_le i₂.isLt (hq_eq ▸ hn_le_q1)
      have hdiv : i₂.val / d < N_d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi2)
      have hmod : i₂.val % d < d := Nat.mod_lt _ (by omega)
      have : N_d * (i₂.val % d) + N_d ≤ N_d * d := by nlinarith
      omega
    have heq := congrArg Fin.val (hγ_inj (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩) h)
    dsimp only at heq
    have hd1 : i₁.val / d < N_d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le i₁.isLt (hq_eq ▸ hn_le_q1))
    have hd2 : i₂.val / d < N_d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le i₂.isLt (hq_eq ▸ hn_le_q1))
    have hmod_eq : i₁.val % d = i₂.val % d := by
      have h1 : (i₁.val / d + N_d * (i₁.val % d)) / N_d = i₁.val % d := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd1, zero_add]
      have h2 : (i₂.val / d + N_d * (i₂.val % d)) / N_d = i₂.val % d := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd2, zero_add]
      rw [heq] at h1; exact h1.symm.trans h2
    have hdiv_eq : i₁.val / d = i₂.val / d := by
      rw [hmod_eq] at heq; exact Nat.add_right_cancel heq
    exact Fin.ext (by
      have h1 := Nat.div_add_mod i₁.val d
      have h2 := Nat.div_add_mod i₂.val d
      rw [hdiv_eq, hmod_eq] at h1; omega)
  -- Check ValidFRS F 1 n k γ α
  have hvalid : ValidFRS F 1 n k γ α := {
    hs := le_rfl
    hn := by have := hn_ge_N0; dsimp [n]; omega
    hk_pos := by omega
    hk_le := by
      have hR1 : R < 1 := by rcases hR_ub with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have : k ≤ n := Nat.floor_le_of_le (by nlinarith : R * (n : ℝ) ≤ (n : ℝ))
      simpa using this
    hq := by omega
    hγ_ne := hγ_ne
    hγ_gen := hγ_gen
    hα_ne := fun i => pow_ne_zero _ hγ_ne
    hdistinct := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
      have hj1 : j₁ = 0 := Fin.ext (by omega)
      have hj2 : j₂ = 0 := Fin.ext (by omega)
      subst hj1; subst hj2
      simp only [Fin.val_zero, pow_zero, one_mul] at h
      exact Prod.ext (hα_inj h) rfl
  }
  -- Check q ≤ C_q * n
  have hq_le : (Fintype.card F : ℝ) ≤ ((N_d : ℝ) * R + 2) * (n : ℝ) := by
    have h1 : (q : ℝ) = (N_d : ℝ) * (d : ℝ) + 1 := by
      have : q = N_d * d + 1 := by omega
      exact_mod_cast this
    have h2 : (d : ℝ) < R * (n : ℝ) := by push_cast at hRn_ge; linarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvalid.hn
    change (q : ℝ) ≤ _
    nlinarith
  -- Construct the 4 polynomials S = {0, f1, f2, f1 + f2}
  let w : F := γ ^ d
  have hw_pow : w ^ N_d = 1 := by
    dsimp [w]; rw [← pow_mul]
    have hpow : d * N_d = orderOf γ := by rw [mul_comm, hq_eq]; exact hγ_gen.symm
    rw [hpow]; exact pow_orderOf_eq_one γ
  have hα_pow : ∀ i : Fin n, (α i) ^ d = w ^ (i.val / d) := by
    intro i; dsimp [α, w]
    have hpow : N_d * d = orderOf γ := by rw [hq_eq]; exact hγ_gen.symm
    rw [← pow_mul, add_mul, pow_add, mul_comm (i.val / d) d, pow_mul,
        show N_d * (i.val % d) * d = (N_d * d) * (i.val % d) by ring,
        pow_mul, hpow, pow_orderOf_eq_one, one_pow, mul_one]
  -- c₁ = 1 = w^0, c₂ = w^1, c₃ = w^2 are pairwise distinct since N_d ≥ 7
  let c₁ : F := w ^ 0
  let c₂ : F := w ^ 1
  let c₃ : F := w ^ 2
  have hc_ne : c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
    have hinj_w : ∀ a b : ℕ, a < 3 → b < 3 → w ^ a = w ^ b → a = b := by
      intro a b ha hb heq
      have h1 : γ ^ (d * a) = γ ^ (d * b) := by simpa [w, pow_mul] using heq
      have hlt1 : d * a < q - 1 := by rw [← hq_eq]; nlinarith
      have hlt2 : d * b < q - 1 := by rw [← hq_eq]; nlinarith
      have h2 := congrArg Fin.val (hγ_inj (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩) h1)
      dsimp only at h2; nlinarith
    exact ⟨fun h => by have := hinj_w 0 1 (by omega) (by omega) h; omega,
           fun h => by have := hinj_w 0 2 (by omega) (by omega) h; omega,
           fun h => by have := hinj_w 1 2 (by omega) (by omega) h; omega⟩
  let lam : F := (c₃ - c₁) / (c₂ - c₃)
  have hlam_ne0 : lam ≠ 0 := div_ne_zero (sub_ne_zero.mpr hc_ne.2.1.symm) (sub_ne_zero.mpr hc_ne.2.2)
  have hlam_ne_neg1 : 1 + lam ≠ 0 := by
    intro h
    have h1 : c₂ - c₃ ≠ 0 := sub_ne_zero.mpr hc_ne.2.2
    have h2 : (c₂ - c₃) + (c₃ - c₁) = 0 := by
      have := mul_eq_zero_of_right (c₂ - c₃) h
      rw [mul_add, mul_one, mul_div_cancel₀ _ h1] at this; exact this
    have h3 : c₂ - c₁ = 0 := by linear_combination h2
    exact hc_ne.1 (sub_eq_zero.mp h3).symm
  let f₁ : Polynomial F := Polynomial.X ^ d - Polynomial.C c₁
  let f₂ : Polynomial F := Polynomial.C lam * (Polynomial.X ^ d - Polynomial.C c₂)
  let msgs : Fin 4 → Polynomial F := ![0, f₁, f₂, f₁ + f₂]
  have hf12_sum : f₁ + f₂ = Polynomial.C (1 + lam) * (Polynomial.X ^ d - Polynomial.C c₃) := by
    have hconst : c₁ + lam * c₂ = (1 + lam) * c₃ := by
      have h1 : c₂ - c₃ ≠ 0 := sub_ne_zero.mpr hc_ne.2.2
      dsimp [lam]; field_simp [h1]; ring
    ext j
    simp only [f₁, f₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases hj0 : j = 0
    · subst hj0; simp only [show (0 : ℕ) ≠ d by omega, ite_false, ite_true]; linear_combination -hconst
    · by_cases hjd : j = d
      · subst hjd; simp only [hj0, ite_false, ite_true]; ring
      · simp only [hj0, hjd, ite_false]; ring
  -- All 4 messages are pairwise distinct and have degree < k
  have hmsgs_inj : Function.Injective msgs := by
    have hf1_ne0 : f₁ ≠ 0 := fun h => by
      have := congrArg (fun P => P.coeff d) h
      simp [f₁, Polynomial.coeff_C, show d ≠ 0 by omega] at this
    have hf2_ne0 : f₂ ≠ 0 := fun h => by
      have := congrArg (fun P => P.coeff d) h
      simp [f₂, Polynomial.coeff_C, show d ≠ 0 by omega, hlam_ne0] at this
    have hf12_ne0 : f₁ + f₂ ≠ 0 := fun h => by
      have h' := congrArg (fun P => P.coeff d) (hf12_sum.symm.trans h)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
          Polynomial.coeff_C, if_neg (by omega), sub_zero, mul_one, Polynomial.coeff_zero] at h'
      exact hlam_ne_neg1 h'
    have hf1_ne_f2 : f₁ ≠ f₂ := fun h => by
      have hd_eq := congrArg (fun P => P.coeff d) h
      simp [f₁, f₂, Polynomial.coeff_C, show d ≠ 0 by omega] at hd_eq
      have h0_eq := congrArg (fun P => P.coeff 0) h
      simp [f₁, f₂, Polynomial.coeff_C, show (0 : ℕ) ≠ d by omega] at h0_eq
      rw [← hd_eq, one_mul] at h0_eq
      exact hc_ne.1 h0_eq
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [msgs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hab ⊢
    all_goals first
      | rfl
      | exact absurd hab.symm hf1_ne0
      | exact absurd hab.symm hf2_ne0
      | exact absurd hab.symm hf12_ne0
      | exact absurd hab hf1_ne0
      | exact absurd hab hf2_ne0
      | exact absurd hab hf12_ne0
      | exact absurd hab hf1_ne_f2
      | exact absurd hab.symm hf1_ne_f2
      | exact absurd (add_left_cancel (by simpa using hab : f₁ + 0 = f₁ + f₂)).symm hf2_ne0
      | exact absurd (add_left_cancel (by simpa using hab.symm : f₁ + 0 = f₁ + f₂)).symm hf2_ne0
      | exact absurd (add_right_cancel (by simpa using hab : 0 + f₂ = f₁ + f₂)).symm hf1_ne0
      | exact absurd (add_right_cancel (by simpa using hab.symm : 0 + f₂ = f₁ + f₂)).symm hf1_ne0
  have hmsgs_deg : ∀ m : Fin 4, msgs m ∈ Polynomial.degreeLT F k := by
    have hXd : (Polynomial.X ^ d : Polynomial F) ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast hk_gt_d
    have hC : ∀ c : F, Polynomial.C c ∈ Polynomial.degreeLT F k := fun c => by
      rw [Polynomial.mem_degreeLT]; exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hvalid.hk_pos)
    have hf1_d : f₁ ∈ Polynomial.degreeLT F k := (Polynomial.degreeLT F k).sub_mem hXd (hC c₁)
    have hf2_d : f₂ ∈ Polynomial.degreeLT F k := by
      have h1 : Polynomial.X ^ d - Polynomial.C c₂ ∈ Polynomial.degreeLT F k :=
        (Polynomial.degreeLT F k).sub_mem hXd (hC c₂)
      rw [Polynomial.mem_degreeLT] at h1 ⊢
      exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (by rw [Polynomial.degree_C hlam_ne0, zero_add]; exact h1)
    intro m; fin_cases m
    · exact (Polynomial.degreeLT F k).zero_mem
    · exact hf1_d
    · exact hf2_d
    · exact (Polynomial.degreeLT F k).add_mem hf1_d hf2_d
  -- Structured blocks B_struct = {i : Fin n | i.val < 3 * d}
  have h3d_lt_n : 3 * d < n := by
    have hR_lt_third : R < 1 / 3 := by rcases hR_ub with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (3 * d : ℝ) * R < (d : ℝ) := by nlinarith
    have h2 : (3 * d : ℝ) * R < R * (n : ℝ) := by push_cast at hRn_ge; linarith
    have h3 : (3 * d : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right (by linarith : (3 * d : ℝ) * R < (n : ℝ) * R) (le_of_lt hR0)
    exact_mod_cast h3
  let B_struct : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < 3 * d
  have hB_card : B_struct.card = 3 * d := by
    have hbij : (Finset.univ : Finset (Fin (3 * d))).image (fun j : Fin (3 * d) => (⟨j.val, lt_trans j.isLt h3d_lt_n⟩ : Fin n)) = B_struct := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, B_struct, Finset.mem_filter]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; exact this)), Finset.card_fin]
  -- Define S_struct i of size ≤ 2 on B_struct
  let S_struct : Fin n → Finset (Fin 1 → F) := fun i =>
    if i.val < d then {fun _ => 0, fun _ => f₂.eval (α i)}
    else {fun _ => 0, fun _ => f₁.eval (α i)}
  have hS_struct_card : ∀ i ∈ B_struct, (S_struct i).card ≤ 2 := fun i _ => by
    dsimp only [S_struct]; split_ifs <;> exact Finset.card_le_two
  -- Helper: count blocks in [a*d, (a+1)*d) for a ∈ {0, 1, 2}
  have hgroup_card : ∀ a : ℕ, a < 3 → (B_struct.filter fun i : Fin n => i.val / d = a).card = d := by
    intro a ha
    have hbij : (Finset.univ : Finset (Fin d)).image (fun u : Fin d => (⟨a * d + u.val, by nlinarith [u.isLt]⟩ : Fin n)) =
        B_struct.filter (fun i : Fin n => i.val / d = a) := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, B_struct, Finset.mem_filter]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨by nlinarith [u.isLt], ?_⟩
        change (a * d + u.val) / d = a
        rw [Nat.mul_comm a d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.isLt, add_zero]
      · rintro ⟨hlt, hdiv⟩
        refine ⟨⟨i.val % d, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        have := Nat.div_add_mod i.val d; rw [hdiv] at this; linarith
    rw [← hbij, Finset.card_image_of_injective _ (fun u v h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  -- Evaluate msgs on each group a ∈ {0, 1, 2}
  have heval_g0 : ∀ i : Fin n, i.val / d = 0 → ∀ m : Fin 4, frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i := by
    intro i hi m
    have hilt : i.val < d := by have := Nat.div_add_mod i.val d; rw [hi] at this; have := Nat.mod_lt i.val (by omega : 0 < d); omega
    have hpow : (α i) ^ d = c₁ := by rw [hα_pow i, hi]
    have hf1_0 : f₁.eval (α i) = 0 := by simp [f₁, hpow]
    dsimp only [S_struct]; rw [if_pos hilt]
    fin_cases m
    · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
    · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf1_0]))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf1_0]))
  have heval_g1 : ∀ i : Fin n, i.val / d = 1 → ∀ m : Fin 4, frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i := by
    intro i hi m
    have hige : ¬ i.val < d := by have := Nat.div_add_mod i.val d; rw [hi] at this; omega
    have hpow : (α i) ^ d = c₂ := by rw [hα_pow i, hi]
    have hf2_0 : f₂.eval (α i) = 0 := by simp [f₂, hpow]
    dsimp only [S_struct]; rw [if_neg hige]
    fin_cases m
    · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
    · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf2_0]))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf2_0]))
  have heval_g2 : ∀ i : Fin n, i.val / d = 2 →
      (∀ m : Fin 4, m ≠ 2 → frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i) ∧
      (p = 2 → frsCodeword (s := 1) γ α (msgs 2) i ∈ S_struct i) := by
    intro i hi
    have hige : ¬ i.val < d := by have := Nat.div_add_mod i.val d; rw [hi] at this; omega
    have hpow : (α i) ^ d = c₃ := by rw [hα_pow i, hi]
    have hf12_0 : (f₁ + f₂).eval (α i) = 0 := by rw [hf12_sum]; simp [hpow]
    dsimp only [S_struct]; rw [if_neg hige]
    constructor
    · intro m hm; fin_cases m
      · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j]))
      · exact absurd rfl hm
      · exact Finset.mem_insert.mpr (Or.inl (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf12_0]))
    · intro hp2_eq
      have hchar2 : CharP F 2 := hp2_eq ▸ hcharF
      have hf2_eq : f₂.eval (α i) = f₁.eval (α i) := by
        have hsum0 : f₁.eval (α i) + f₂.eval (α i) = 0 := by simpa using hf12_0
        have h2x : f₁.eval (α i) + f₁.eval (α i) = 0 := by
          rw [← two_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero F 2, zero_mul]
        exact add_left_cancel (hsum0.trans h2x.symm)
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by funext j; simp [msgs, frsCodeword, Fin.eq_zero j, hf2_eq]))
  -- Structured hit lower bounds
  have hstruct_2d : ∀ m : Fin 4, 2 * d ≤ (B_struct.filter fun i => frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i).card := by
    intro m
    let G0 := B_struct.filter fun i : Fin n => i.val / d = 0
    let G1 := B_struct.filter fun i : Fin n => i.val / d = 1
    have hdisj : Disjoint G0 G1 := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hsub : G0 ∪ G1 ⊆ B_struct.filter fun i => frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i := by
      intro i hi; rcases Finset.mem_union.mp hi with h0 | h1
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0).1, heval_g0 i (Finset.mem_filter.mp h0).2 m⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, heval_g1 i (Finset.mem_filter.mp h1).2 m⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hgroup_card 0 (by omega), hgroup_card 1 (by omega)] at this; omega
  have hstruct_3d : ∀ m : Fin 4, (p = 2 ∨ m ≠ 2) →
      3 * d ≤ (B_struct.filter fun i => frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i).card := by
    intro m hm
    have hsub : B_struct ⊆ B_struct.filter fun i => frsCodeword (s := 1) γ α (msgs m) i ∈ S_struct i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hi, ?_⟩
      have hdiv_lt : i.val / d < 3 := Nat.div_lt_of_lt_mul (by have := (Finset.mem_filter.mp hi).2; omega)
      interval_cases hdv : i.val / d
      · exact heval_g0 i hdv m
      · exact heval_g1 i hdv m
      · rcases hm with hp2' | hm2
        · by_cases h2 : m = 2
          · subst h2; exact (heval_g2 i hdv).2 hp2'
          · exact (heval_g2 i hdv).1 m h2
        · exact (heval_g2 i hdv).1 m hm2
    have := Finset.card_le_card hsub; rw [hB_card] at this; exact this
  -- Apply cyclic filling and conclude failure!
  refine ⟨n, F, inferInstance, inferInstance, inferInstance, γ, α, hn_ge_N0, hcharF, hq_le, hvalid, ?_⟩
  unfold IsFRSListRecoverable; push Not
  by_cases hp2_eq : p = 2
  · -- Characteristic 2: extra m = (n - 3 * d) / 2 for all m : Fin 4
    let extra : Fin 4 → ℕ := fun _ => (n - 3 * d) / 2
    have hextra_le : ∀ m : Fin 4, extra m ≤ n - B_struct.card := fun _ => by rw [hB_card]; dsimp [extra]; omega
    have hextra_sum : ∑ m : Fin 4, extra m ≤ 2 * (n - B_struct.card) := by
      rw [hB_card]; simp only [extra, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    obtain ⟨S, hS_card, hS_hits⟩ := cyclic_fill_exists (γ := γ) (α := α) msgs B_struct S_struct hS_struct_card extra hextra_le hextra_sum
    refine ⟨S, hS_card, Finset.univ.image msgs, ?_, ?_, ?_⟩
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩; exact hmsgs_deg m
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩
      have hhit := hS_hits m
      have h3 := hstruct_3d m (Or.inl hp2_eq)
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := 1) γ α (msgs m)) S
      have hhit_lb : 3 * d + (n - 3 * d) / 2 ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs m)) S :=
        le_trans (Nat.add_le_add_right h3 _) hhit
      have hmiss_nat : 2 * frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S ≤ n - 3 * d + 2 := by omega
      have hmiss_r : (frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S : ℝ) ≤
          ((n : ℝ) - 3 * (d : ℝ) + 2) / 2 := by
        have : (2 : ℝ) * (frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S : ℝ) ≤ (n : ℝ) - 3 * (d : ℝ) + 2 := by
          have h1 : (2 * frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S : ℕ) + 3 * d ≤ n + 2 := by omega
          have h1r : (2 : ℝ) * (frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S : ℝ) + 3 * (d : ℝ) ≤ (n : ℝ) + 2 := by
            exact_mod_cast h1
          linarith
        linarith
      have hd_lb : R * (n : ℝ) - 2 ≤ (d : ℝ) := by
        have hR1 : R < 1 := by rcases hR_ub with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
        linarith
      rw [if_pos hp2_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
      have heq : ((1 / 2 - 3 / 2 * R) + 10 / (n : ℝ)) * (n : ℝ) =
          (1 / 2 - 3 / 2 * R) * (n : ℝ) + 10 := by field_simp [ne_of_gt hn_pos]
      linarith
    · rw [Finset.card_image_of_injective _ hmsgs_inj, Finset.card_fin]; omega
  · -- Odd characteristic: R < 2/9, H = (2n + 5d) / 4
    have hR29 : R < 2 / 9 := by rcases hR_ub with ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hp2_eq; exact h
    let H := (2 * n + 5 * d) / 4
    have h3d_le_H : 3 * d ≤ H := by
      -- Need 12 * d ≤ 2 * n + 5 * d ↔ 7 * d ≤ 2 * n, true since R < 2/9 < 2/7!
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (7 * d : ℝ) * R < 2 * (d : ℝ) := by nlinarith
      have h2 : (7 * d : ℝ) * R < 2 * (R * (n : ℝ)) := by push_cast at hRn_ge; linarith
      have h3 : (7 * d : ℝ) < 2 * (n : ℝ) := lt_of_mul_lt_mul_right (by linarith : (7 * d : ℝ) * R < (2 * (n : ℝ)) * R) (le_of_lt hR0)
      have hnat : 7 * d < 2 * n := by exact_mod_cast h3
      dsimp [H]; omega
    have hH2d_le : H - 2 * d ≤ n - 3 * d := by
      -- Need H + d ≤ n ↔ 2n + 5d + 4d ≤ 4n ↔ 9d ≤ 2n, true since R < 2/9!
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (9 * d : ℝ) * R < 2 * (d : ℝ) := by nlinarith
      have h2 : (9 * d : ℝ) * R < 2 * (R * (n : ℝ)) := by push_cast at hRn_ge; linarith
      have h3 : (9 * d : ℝ) < 2 * (n : ℝ) := lt_of_mul_lt_mul_right (by linarith : (9 * d : ℝ) * R < (2 * (n : ℝ)) * R) (le_of_lt hR0)
      have hnat : 9 * d < 2 * n := by exact_mod_cast h3
      dsimp [H]; omega
    let extra : Fin 4 → ℕ := ![H - 3 * d, H - 3 * d, H - 2 * d, H - 3 * d]
    have hextra_le : ∀ m : Fin 4, extra m ≤ n - B_struct.card := fun m => by
      rw [hB_card]; fin_cases m <;> dsimp [extra] <;> omega
    have hextra_sum : ∑ m : Fin 4, extra m ≤ 2 * (n - B_struct.card) := by
      rw [hB_card, Fin.sum_univ_four]; dsimp [extra, H]; omega
    obtain ⟨S, hS_card, hS_hits⟩ := cyclic_fill_exists (γ := γ) (α := α) msgs B_struct S_struct hS_struct_card extra hextra_le hextra_sum
    refine ⟨S, hS_card, Finset.univ.image msgs, ?_, ?_, ?_⟩
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩; exact hmsgs_deg m
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨m, _, rfl⟩
      have hhit := hS_hits m
      have hH_le_hit : H ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs m)) S := by
        fin_cases m
        · have h3 := hstruct_3d 0 (Or.inr (by decide))
          have h1 : 3 * d + extra 0 ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs 0)) S :=
            le_trans (Nat.add_le_add_right h3 _) hhit
          dsimp [extra] at h1; exact le_trans (by omega) h1
        · have h3 := hstruct_3d 1 (Or.inr (by decide))
          have h1 : 3 * d + extra 1 ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs 1)) S :=
            le_trans (Nat.add_le_add_right h3 _) hhit
          dsimp [extra] at h1; exact le_trans (by omega) h1
        · have h2 := hstruct_2d 2
          have h1 : 2 * d + extra 2 ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs 2)) S :=
            le_trans (Nat.add_le_add_right h2 _) hhit
          dsimp [extra] at h1; exact le_trans (by omega) h1
        · have h3 := hstruct_3d 3 (Or.inr (by decide))
          have h1 : 3 * d + extra 3 ≤ frsHitCount (frsCodeword (s := 1) γ α (msgs 3)) S :=
            le_trans (Nat.add_le_add_right h3 _) hhit
          dsimp [extra] at h1; exact le_trans (by omega) h1
      have hadd := frsMissCount_add_frsHitCount (frsCodeword (s := 1) γ α (msgs m)) S
      have hmiss_nat : 4 * frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S + 5 * d ≤ 2 * n + 4 := by
        dsimp [H] at hH_le_hit; omega
      have hmiss_r : (4 : ℝ) * (frsMissCount (frsCodeword (s := 1) γ α (msgs m)) S : ℝ) + 5 * (d : ℝ) ≤ 2 * (n : ℝ) + 4 := by
        exact_mod_cast hmiss_nat
      have hd_lb : R * (n : ℝ) - 2 ≤ (d : ℝ) := by
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
        linarith
      rw [if_neg hp2_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hvalid.hn
      have heq : ((1 / 2 - 5 / 4 * R) + 10 / (n : ℝ)) * (n : ℝ) =
          (1 / 2 - 5 / 4 * R) * (n : ℝ) + 10 := by field_simp [ne_of_gt hn_pos]
      linarith
    · rw [Finset.card_image_of_injective _ hmsgs_inj, Finset.card_fin]; omega

end Theorem4Part1

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
