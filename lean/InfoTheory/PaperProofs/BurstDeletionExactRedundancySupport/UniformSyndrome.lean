import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.MarkerRecovery
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.TwoLengthSeparation

/-!
# Uniform $q$-ary Variable-Length Burst Syndrome and Asymptotics

Formalizes:
- Theorem 4 (`thm:uniform`): `uniform_syndrome_size`, `uniform_syndrome_deletion_correct`,
  and `uniform_syndrome_insertion_correct`, with explicit constant `C_0 = 1026` and exponent `373`.
- Corollary 2 (`cor:uniform`): `uniform_asymptotics_part1`, `uniform_asymptotics_part2`,
  and `uniform_asymptotics_part3` (`Θ(log₂ b)` separation at `n = 2b`).
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators Classical

section UniformParams

/-- Boundary neighborhood size bound `J = 21 * (2 * H + 8 * b + 1) ≤ 134589 * b^5 * d^2`. -/
noncomputable def uniformJ (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  21 * (2 * markerH q b hq hb + 8 * b + 1)

lemma uniformJ_le {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) :
    uniformJ q b hq hb ≤ 134589 * b ^ 5 * (bitWidth q) ^ 2 := by
  have hH := markerH_lt hq hb
  have hd := bitWidth_pos hq
  have hb5 : b ≤ b ^ 5 * (bitWidth q) ^ 2 := by
    have h1 : 1 ≤ b ^ 4 * (bitWidth q) ^ 2 := by
      have : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b (by omega)
      have : 1 ≤ (bitWidth q) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      nlinarith
    nlinarith
  have h1 : 1 ≤ b ^ 5 * (bitWidth q) ^ 2 := by omega
  unfold uniformJ
  nlinarith

lemma uniformJ_pos {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) : 1 ≤ uniformJ q b hq hb := by
  unfold uniformJ; omega

/-- Maximum degree bound `D_1 = 2 * b * J^2` for block graph `H_B`. -/
noncomputable def uniformD1 (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  2 * b * (uniformJ q b hq hb) ^ 2

/-- Block label bit-length `m_1 = J * d`. -/
noncomputable def uniformM1 (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  uniformJ q b hq hb * bitWidth q

/-- Prime `P' ∈ [D_1 * m_1, 2 * D_1 * m_1]` for block Linial coloring. -/
noncomputable def uniformP' (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  primeInInterval (uniformD1 q b hq hb * uniformM1 q b hq hb) (by
    have hJ := uniformJ_pos hq hb
    have hd := bitWidth_pos hq
    have hD : 2 ≤ uniformD1 q b hq hb := by unfold uniformD1; nlinarith
    have hM : 1 ≤ uniformM1 q b hq hb := by unfold uniformM1; nlinarith
    nlinarith)

lemma uniformP'_spec {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) :
    let P' := uniformP' q b hq hb
    P'.Prime ∧
    uniformD1 q b hq hb * (uniformM1 q b hq hb - 1) < P' ∧
    P' ≤ 4 * 134589 ^ 3 * b ^ 16 * (bitWidth q) ^ 7 := by
  have hJ := uniformJ_pos hq hb
  have hd := bitWidth_pos hq
  have hsp := primeInInterval_spec (k := uniformD1 q b hq hb * uniformM1 q b hq hb) (by
    have hD : 2 ≤ uniformD1 q b hq hb := by unfold uniformD1; nlinarith
    have hM : 1 ≤ uniformM1 q b hq hb := by unfold uniformM1; nlinarith
    nlinarith)
  refine ⟨hsp.1, ?_, ?_⟩
  · have hDpos : 1 ≤ uniformD1 q b hq hb := by unfold uniformD1; nlinarith
    have hMpos : 1 ≤ uniformM1 q b hq hb := by unfold uniformM1; nlinarith
    have hlt : uniformD1 q b hq hb * (uniformM1 q b hq hb - 1) <
        uniformD1 q b hq hb * uniformM1 q b hq hb :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_lt_of_le hlt hsp.2.1
  · have hJle := uniformJ_le hq hb
    have hJ3 : (uniformJ q b hq hb) ^ 3 ≤ (134589 * b ^ 5 * (bitWidth q) ^ 2) ^ 3 :=
      Nat.pow_le_pow_left hJle 3
    have heq : 2 * (uniformD1 q b hq hb * uniformM1 q b hq hb) =
        4 * b * (uniformJ q b hq hb) ^ 3 * bitWidth q := by
      unfold uniformD1 uniformM1; ring
    have hrhs : 4 * b * (134589 * b ^ 5 * (bitWidth q) ^ 2) ^ 3 * bitWidth q =
        4 * 134589 ^ 3 * b ^ 16 * (bitWidth q) ^ 7 := by ring
    calc uniformP' q b hq hb ≤ 2 * (uniformD1 q b hq hb * uniformM1 q b hq hb) := hsp.2.2
      _ = 4 * b * (uniformJ q b hq hb) ^ 3 * bitWidth q := heq
      _ ≤ 4 * b * (134589 * b ^ 5 * (bitWidth q) ^ 2) ^ 3 * bitWidth q := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ3)
      _ = 4 * 134589 ^ 3 * b ^ 16 * (bitWidth q) ^ 7 := hrhs

/-- Certified exact integer constant inequality for `C_0 = 1026`:
    `7371 * 2600^309 * (4 * 134589^3)^4 ≤ 1026^373`. -/
lemma certified_const_1026 :
    7371 * 2600 ^ 309 * (4 * 134589 ^ 3) ^ 4 ≤ 1026 ^ 373 := by
  have h1 : 2600 ^ 77 ≤ 1026 ^ 87 * 10 := by norm_num
  have h2 : 7371 * 2600 * 10 ^ 4 * (4 * 134589 ^ 3) ^ 4 ≤ 1026 ^ 25 := by norm_num
  have h3 : (2600 ^ 77) ^ 4 ≤ (1026 ^ 87 * 10) ^ 4 := Nat.pow_le_pow_left h1 4
  have hpow1 : 2600 ^ 309 = (2600 ^ 77) ^ 4 * 2600 := by rw [← pow_mul, ← pow_succ]
  have hpow2 : (1026 ^ 87 * 10) ^ 4 = 1026 ^ 348 * 10 ^ 4 := by rw [mul_pow, ← pow_mul]
  have hpow3 : 1026 ^ 348 * 1026 ^ 25 = 1026 ^ 373 := by rw [← pow_add]
  calc 7371 * 2600 ^ 309 * (4 * 134589 ^ 3) ^ 4
      = (2600 ^ 77) ^ 4 * (7371 * 2600 * (4 * 134589 ^ 3) ^ 4) := by rw [hpow1]; ring
    _ ≤ (1026 ^ 87 * 10) ^ 4 * (7371 * 2600 * (4 * 134589 ^ 3) ^ 4) :=
        Nat.mul_le_mul_right _ h3
    _ = 1026 ^ 348 * (7371 * 2600 * 10 ^ 4 * (4 * 134589 ^ 3) ^ 4) := by rw [hpow2]; ring
    _ ≤ 1026 ^ 348 * 1026 ^ 25 := Nat.mul_le_mul_left _ h2
    _ = 1026 ^ 373 := hpow3

end UniformParams

section BlockColoring

/-- Global column sums `C_j(x) = ∑_{i ≡ j mod b} x_i mod q` for `0 ≤ j < b`. -/
def globalColSums {q n : ℕ} (b : ℕ) (x : Word q n) : Fin b → ZMod q :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % b = j.val), ((x i).val : ZMod q)

/-- Block-relative boundary set `E_B`: coordinates in `Fin lenB` within distance `H + 4b`
    of some boundary in `bnds : List ℕ`. -/
noncomputable def blockBoundarySet (q b lenB : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (bnds : List ℕ) : Finset (Fin lenB) :=
  Finset.univ.filter (fun i : Fin lenB =>
    ∃ c ∈ bnds, Int.natAbs ((i.val : ℤ) - c) ≤ markerH q b hq hb + 4 * b)

lemma card_blockBoundarySet_le {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    {bnds : List ℕ} (hbnds : bnds.length ≤ 21) :
    (blockBoundarySet q b lenB hq hb bnds).card ≤ uniformJ q b hq hb := by
  let R := markerH q b hq hb + 4 * b
  have hsub : blockBoundarySet q b lenB hq hb bnds ⊆
      bnds.toFinset.biUnion (fun c => Finset.univ.filter (fun i : Fin lenB =>
        Int.natAbs ((i.val : ℤ) - c) ≤ R)) := by
    intro i hi
    simp only [blockBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset] at hi ⊢
    exact hi
  have hsingle : ∀ c : ℕ,
      (Finset.univ.filter (fun i : Fin lenB => Int.natAbs ((i.val : ℤ) - c) ≤ R)).card ≤
        2 * R + 1 := by
    intro c
    let S := Finset.univ.filter (fun i : Fin lenB => Int.natAbs ((i.val : ℤ) - c) ≤ R)
    have hinj : Set.InjOn Fin.val (S : Set (Fin lenB)) := fun _ _ _ _ h => Fin.ext h
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (c - R) (c + R)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Icc] at hx ⊢
          rcases hx with ⟨i, hi, rfl⟩; omega
      _ = (c + R) + 1 - (c - R) := Nat.card_Icc _ _
      _ ≤ 2 * R + 1 := by omega
  calc (blockBoundarySet q b lenB hq hb bnds).card
      ≤ (bnds.toFinset.biUnion (fun c => Finset.univ.filter (fun i : Fin lenB =>
          Int.natAbs ((i.val : ℤ) - c) ≤ R))).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ bnds.toFinset, (Finset.univ.filter (fun i : Fin lenB =>
          Int.natAbs ((i.val : ℤ) - c) ≤ R)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ bnds.toFinset, (2 * R + 1) := Finset.sum_le_sum (fun c _ => hsingle c)
    _ = bnds.toFinset.card * (2 * R + 1) := by simp
    _ ≤ bnds.length * (2 * R + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le bnds)
    _ ≤ 21 * (2 * R + 1) := Nat.mul_le_mul_right _ hbnds
    _ = uniformJ q b hq hb := by dsimp [R, uniformJ]; ring

/-- Binary label of length `m_1 = J * d` for `α : Word q lenB` on `E_B`. -/
noncomputable def blockLabel {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (EB : Finset (Fin lenB)) (α : Word q lenB) : Fin (uniformM1 q b hq hb) → Bool :=
  let L := EB.sort (· ≤ ·)
  let d := bitWidth q
  fun idx =>
    let posIdx := idx.val / d
    let bit := idx.val % d
    if h : posIdx < L.length then Nat.testBit (α (L[posIdx]'h)).val bit else false

lemma blockLabel_ne_of_diff_in_EB {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    {EB : Finset (Fin lenB)} (hEB : EB.card ≤ uniformJ q b hq hb)
    {α β : Word q lenB} {i : Fin lenB} (hi : i ∈ EB) (hne : α i ≠ β i) :
    blockLabel hq hb EB α ≠ blockLabel hq hb EB β := by
  intro heq
  let L := EB.sort (· ≤ ·)
  have hiL : i ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hi
  rw [List.mem_iff_getElem] at hiL
  rcases hiL with ⟨posIdx, hpos, hget⟩
  have hpos_J : posIdx < uniformJ q b hq hb := by
    have : L.length = EB.card := Finset.length_sort _
    omega
  have hd := bitWidth_pos hq
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases hbit : bit < bitWidth q
  · let idx : Fin (uniformM1 q b hq hb) := ⟨posIdx * bitWidth q + bit, by
      unfold uniformM1; nlinarith⟩
    have hval := congr_fun heq idx
    have hdiv : (posIdx * bitWidth q + bit) / bitWidth q = posIdx := by
      rw [Nat.mul_comm posIdx (bitWidth q), Nat.mul_add_div hd, Nat.div_eq_of_lt hbit, Nat.add_zero]
    have hmod : (posIdx * bitWidth q + bit) % bitWidth q = bit := by
      rw [Nat.mul_comm posIdx (bitWidth q), Nat.mul_add_mod, Nat.mod_eq_of_lt hbit]
    simp only [blockLabel, idx, hdiv, hmod, hpos, ↓reduceDIte, L, hget] at hval
    exact hval
  · have hlt1 : (α i).val < 2 ^ bit := by
      calc (α i).val < q := (α i).isLt
        _ ≤ 2 ^ bitWidth q := Nat.le_pow_clog (by omega) q
        _ ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt2 : (β i).val < 2 ^ bit := by
      calc (β i).val < q := (β i).isLt
        _ ≤ 2 ^ bitWidth q := Nat.le_pow_clog (by omega) q
        _ ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Adjacency in block graph `H_B`: `α` and `β` are distinct, have equal block-relative
    column sums, first and last mismatches `ℓ_B, u_B ∈ E_B`, and shift by some `1 ≤ s ≤ b`
    on `[ℓ_B, u_B]`. -/
def blockAdj {q b lenB : ℕ} (EB : Finset (Fin lenB)) (α β : Word q lenB) : Prop :=
  α ≠ β ∧
  globalColSums b α = globalColSums b β ∧
  ∃ (ℓ u : Fin lenB), ℓ ∈ EB ∧ u ∈ EB ∧ ℓ.val ≤ u.val ∧
    (∀ i : Fin lenB, i.val < ℓ.val → α i = β i) ∧
    (∀ i : Fin lenB, u.val < i.val → α i = β i) ∧
    α ℓ ≠ β ℓ ∧ α u ≠ β u ∧
    ∃ s, 1 ≤ s ∧ s ≤ b ∧
      ((∀ i (hi1 : ℓ.val ≤ i) (hi2 : i + s ≤ u.val), β ⟨i, by omega⟩ = α ⟨i + s, by omega⟩) ∨
       (∀ i (hi1 : ℓ.val ≤ i) (hi2 : i + s ≤ u.val), α ⟨i, by omega⟩ = β ⟨i + s, by omega⟩))

lemma blockAdj_symm {q b lenB : ℕ} {EB : Finset (Fin lenB)} {α β : Word q lenB}
    (h : blockAdj (b := b) EB α β) : blockAdj (b := b) EB β α := by
  rcases h with ⟨hne, hcs, ℓ, u, hℓ, hu, hlu, hpre, hsuf, hℓne, hune, s, hs1, hsb, hsh⟩
  refine ⟨hne.symm, hcs.symm, ℓ, u, hℓ, hu, hlu, fun i hi => (hpre i hi).symm,
    fun i hi => (hsuf i hi).symm, hℓne.symm, hune.symm, s, hs1, hsb, hsh.symm⟩

set_option maxHeartbeats 800000 in
/-- Degree bound for `H_B`: every `α : Word q lenB` has at most `D_1 = 2 * b * J^2`
    neighbors in `H_B`! -/
lemma card_blockNeighbors_le {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    {EB : Finset (Fin lenB)} (hEB : EB.card ≤ uniformJ q b hq hb) (α : Word q lenB) :
    (Finset.univ.filter (fun β : Word q lenB => blockAdj (b := b) EB α β)).card ≤
      uniformD1 q b hq hb := by
  let N := Finset.univ.filter (fun β : Word q lenB => blockAdj (b := b) EB α β)
  -- If `N` is empty, card is `0 ≤ D1`; if `N` is nonempty, `0 < lenB`!
  by_cases hN : N = ∅
  · change N.card ≤ _; rw [hN, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨β0, hβ0⟩ := Finset.nonempty_iff_ne_empty.mpr hN
    have hlen_pos : 0 < lenB := by
      have hne := (Finset.mem_filter.mp hβ0).2.1
      by_contra h0; have hlen0 : lenB = 0 := by omega
      subst hlen0; exact hne (funext fun i => Fin.elim0 i)
    let wit : Word q lenB → Fin lenB × Fin lenB × Fin b × Bool := fun β =>
      if h : blockAdj (b := b) EB α β then
        let ℓ := h.2.2.choose
        let h1 := h.2.2.choose_spec
        let u := h1.choose
        let h2 := h1.choose_spec
        let s := h2.2.2.2.2.2.2.2.choose
        let hs := h2.2.2.2.2.2.2.2.choose_spec
        let dir : Bool := decide (∀ i (hi1 : ℓ.val ≤ i) (hi2 : i + s ≤ u.val),
          β ⟨i, by omega⟩ = α ⟨i + s, by omega⟩)
        (ℓ, u, ⟨s - 1, by omega⟩, dir)
      else (⟨0, hlen_pos⟩, ⟨0, hlen_pos⟩, ⟨0, by omega⟩, false)
    -- Show `wit` is injective on `N`!
    have hinj : Set.InjOn wit (N : Set (Word q lenB)) := by
      intro β1 hβ1 β2 hβ2 heq
      have ha1 := (Finset.mem_filter.mp hβ1).2
      have ha2 := (Finset.mem_filter.mp hβ2).2
      simp only [wit, dif_pos ha1, dif_pos ha2] at heq
      -- Extract identical `(ℓ, u, s, dir)`
      let ℓ1 := ha1.2.2.choose
      have h1_1 := ha1.2.2.choose_spec
      let u1 := h1_1.choose
      have h2_1 := h1_1.choose_spec
      let s1 := h2_1.2.2.2.2.2.2.2.choose
      have hs1 := h2_1.2.2.2.2.2.2.2.choose_spec
      let ℓ2 := ha2.2.2.choose
      have h1_2 := ha2.2.2.choose_spec
      let u2 := h1_2.choose
      have h2_2 := h1_2.choose_spec
      let s2 := h2_2.2.2.2.2.2.2.2.choose
      have hs2 := h2_2.2.2.2.2.2.2.2.choose_spec
      have hℓ_eq : ℓ1 = ℓ2 := congr_arg Prod.fst heq
      have hu_eq : u1 = u2 := congr_arg (fun t => t.2.1) heq
      have hs_eq : s1 = s2 := by
        have h := congr_arg (fun t => t.2.2.1.val) heq
        dsimp only at h
        have := hs1.1; have := hs2.1; omega
      have hdir_eq : decide (∀ i (hi1 : ℓ1.val ≤ i) (hi2 : i + s1 ≤ u1.val),
          β1 ⟨i, by omega⟩ = α ⟨i + s1, by omega⟩) =
        decide (∀ i (hi1 : ℓ2.val ≤ i) (hi2 : i + s2 ≤ u2.val),
          β2 ⟨i, by omega⟩ = α ⟨i + s2, by omega⟩) := congr_arg (fun t => t.2.2.2) heq
      -- Both `β1` and `β2` have equal `globalColSums b` (both equal `globalColSums b α`)!
      have hcs_eq : globalColSums b β1 = globalColSums b β2 := ha1.2.1.symm.trans ha2.2.1
      -- And `β1` and `β2` agree at EVERY coordinate EXCEPT possibly a contiguous block of
      -- at most `s1 ≤ b` coordinates!
      have hagree_outside : ∃ (lo hi : ℕ), hi - lo ≤ b ∧
          ∀ i : Fin lenB, ¬ (lo ≤ i.val ∧ i.val < hi) → β1 i = β2 i := by
        by_cases hfwd : ∀ i (hi1 : ℓ1.val ≤ i) (hi2 : i + s1 ≤ u1.val),
            β1 ⟨i, by omega⟩ = α ⟨i + s1, by omega⟩
        · have hfwd2 : ∀ i (hi1 : ℓ2.val ≤ i) (hi2 : i + s2 ≤ u2.val),
              β2 ⟨i, by omega⟩ = α ⟨i + s2, by omega⟩ := by
            rw [decide_eq_true hfwd] at hdir_eq
            exact of_decide_eq_true hdir_eq.symm
          -- Undetermined interval: `[u1.val + 1 - s1, u1.val + 1)`, length `≤ s1 ≤ b`
          refine ⟨u1.val + 1 - s1, u1.val + 1, by have := hs1.2.1; omega, fun i hout => ?_⟩
          by_cases h1 : i.val < ℓ1.val
          · exact (h2_1.2.2.2.1 i h1).symm.trans (h2_2.2.2.2.1 i (by change i.val < ℓ2.val; rw [← hℓ_eq]; exact h1))
          · by_cases h2 : u1.val < i.val
            · exact (h2_1.2.2.2.2.1 i h2).symm.trans (h2_2.2.2.2.2.1 i (by change u2.val < i.val; rw [← hu_eq]; exact h2))
            · have hi_le : i.val + s1 ≤ u1.val := by omega
              have h1' := hfwd i.val (by omega) hi_le
              have h2' := hfwd2 i.val (by rw [← hℓ_eq]; omega) (by rw [← hu_eq, ← hs_eq]; exact hi_le)
              have hidx : (⟨i.val + s1, by omega⟩ : Fin lenB) = ⟨i.val + s2, by omega⟩ := by
                ext; dsimp; omega
              rw [h1', hidx, ← h2']
        · have hrev1 : ∀ i (hi1 : ℓ1.val ≤ i) (hi2 : i + s1 ≤ u1.val),
              α ⟨i, by omega⟩ = β1 ⟨i + s1, by omega⟩ :=
            hs1.2.2.resolve_left hfwd
          have hfwd2_not : ¬ ∀ i (hi1 : ℓ2.val ≤ i) (hi2 : i + s2 ≤ u2.val),
              β2 ⟨i, by omega⟩ = α ⟨i + s2, by omega⟩ := by
            rw [decide_eq_false hfwd] at hdir_eq
            exact of_decide_eq_false hdir_eq.symm
          have hrev2 : ∀ i (hi1 : ℓ2.val ≤ i) (hi2 : i + s2 ≤ u2.val),
              α ⟨i, by omega⟩ = β2 ⟨i + s2, by omega⟩ :=
            hs2.2.2.resolve_left hfwd2_not
          -- Undetermined interval: `[ℓ1.val, ℓ1.val + s1)`, length `s1 ≤ b`
          refine ⟨ℓ1.val, ℓ1.val + s1, by have := hs1.2.1; omega, fun i hout => ?_⟩
          by_cases h1 : i.val < ℓ1.val
          · exact (h2_1.2.2.2.1 i h1).symm.trans (h2_2.2.2.2.1 i (by change i.val < ℓ2.val; rw [← hℓ_eq]; exact h1))
          · by_cases h2 : u1.val < i.val
            · exact (h2_1.2.2.2.2.1 i h2).symm.trans (h2_2.2.2.2.2.1 i (by change u2.val < i.val; rw [← hu_eq]; exact h2))
            · have hi_ge : ℓ1.val + s1 ≤ i.val := by omega
              have h1' := hrev1 (i.val - s1) (by omega) (by omega)
              have h2' := hrev2 (i.val - s2) (by rw [← hℓ_eq]; omega) (by rw [← hu_eq]; omega)
              have hidx1 : (⟨i.val - s1 + s1, by omega⟩ : Fin lenB) = i := by ext; dsimp; omega
              have hidx2 : (⟨i.val - s2 + s2, by omega⟩ : Fin lenB) = i := by ext; dsimp; omega
              have hidxa : (⟨i.val - s1, by omega⟩ : Fin lenB) = ⟨i.val - s2, by omega⟩ := by
                ext; dsimp; omega
              rw [hidx1] at h1'; rw [hidx2] at h2'
              rw [← h1', hidxa, h2']
      rcases hagree_outside with ⟨lo, hi, hlen_sub, hout⟩
      -- Now deduce `β1 = β2` everywhere using `hcs_eq`!
      funext i
      by_cases hin : lo ≤ i.val ∧ i.val < hi
      · -- For column `c = i.val % b`, `i` is the UNIQUE index in `[lo, hi)` with residue `c`!
        let c : Fin b := ⟨i.val % b, Nat.mod_lt _ (by omega)⟩
        have hcol := congr_fun hcs_eq c
        simp only [globalColSums] at hcol
        let colS := Finset.univ.filter (fun k : Fin lenB => k.val % b = c.val)
        have hi_mem : i ∈ colS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [← Finset.add_sum_erase colS _ hi_mem, ← Finset.add_sum_erase colS _ hi_mem] at hcol
        have hrest : ∑ k ∈ colS.erase i, ((β1 k).val : ZMod q) =
            ∑ k ∈ colS.erase i, ((β2 k).val : ZMod q) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          have hkmod : k.val % b = i.val % b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          have hk_out : ¬ (lo ≤ k.val ∧ k.val < hi) := by
            rintro ⟨h1, h2⟩
            apply hki; ext
            have hdiv_k := Nat.div_add_mod k.val b
            have hdiv_i := Nat.div_add_mod i.val b
            have hq_eq : k.val / b = i.val / b := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hm : (k.val / b + 1) * b ≤ i.val / b * b := Nat.mul_le_mul_right b hlt
                have h1' : (k.val / b + 1) * b = b * (k.val / b) + b := by ring
                have h2' : i.val / b * b = b * (i.val / b) := by ring
                omega
              · have hm : (i.val / b + 1) * b ≤ k.val / b * b := Nat.mul_le_mul_right b hgt
                have h1' : (i.val / b + 1) * b = b * (i.val / b) + b := by ring
                have h2' : k.val / b * b = b * (k.val / b) := by ring
                omega
            rw [hq_eq] at hdiv_k
            omega
          rw [hout k hk_out]
        rw [hrest] at hcol
        have hcast_eq : ((β1 i).val : ZMod q) = ((β2 i).val : ZMod q) := add_right_cancel hcol
        haveI : NeZero q := ⟨by omega⟩
        have hval_eq := congr_arg ZMod.val hcast_eq
        rw [ZMod.val_natCast_of_lt (β1 i).isLt, ZMod.val_natCast_of_lt (β2 i).isLt] at hval_eq
        exact Fin.ext hval_eq
      · exact hout i hin
    -- Map `N` into `EB ×ˢ EB ×ˢ Finset.univ ×ˢ Finset.univ`
    let target : Finset (Fin lenB × Fin lenB × Fin b × Bool) :=
      EB ×ˢ (EB ×ˢ ((Finset.univ : Finset (Fin b)) ×ˢ (Finset.univ : Finset Bool)))
    have hmaps : N.image wit ⊆ target := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨β, hβ, rfl⟩
      have ha := (Finset.mem_filter.mp hβ).2
      simp only [wit, dif_pos ha, target, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨ha.2.2.choose_spec.choose_spec.1, ha.2.2.choose_spec.choose_spec.2.1⟩
    calc N.card = (N.image wit).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card hmaps
      _ = EB.card * (EB.card * (b * 2)) := by
          simp [target, Finset.card_product]
      _ ≤ uniformJ q b hq hb * (uniformJ q b hq hb * (b * 2)) := by
          exact Nat.mul_le_mul hEB (Nat.mul_le_mul_right _ hEB)
      _ = uniformD1 q b hq hb := by unfold uniformD1; ring

/-- Linial color of a block word `α : Word q lenB` in `ZMod (P'^2)`. -/
noncomputable def blockColor {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (EB : Finset (Fin lenB)) (α : Word q lenB) : ZMod ((uniformP' q b hq hb) ^ 2) :=
  let P' := uniformP' q b hq hb
  let N := (Finset.univ.filter (fun β : Word q lenB => blockAdj (b := b) EB α β)).image
    (blockLabel hq hb EB)
  let c := linialColorFromLabels P' (blockLabel hq hb EB α) N
  ((c.1 * P' + c.2 : ℕ) : ZMod (P' ^ 2))

lemma blockColor_ne_of_adj {q b lenB : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    {EB : Finset (Fin lenB)} (hEB : EB.card ≤ uniformJ q b hq hb)
    {α β : Word q lenB} (hadj : blockAdj (b := b) EB α β) :
    blockColor hq hb EB α ≠ blockColor hq hb EB β := by
  let P' := uniformP' q b hq hb
  have hP' := uniformP'_spec hq hb
  have hcard_a : ((Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB α γ)).image
      (blockLabel hq hb EB)).card ≤ uniformD1 q b hq hb :=
    le_trans Finset.card_image_le (card_blockNeighbors_le hq hb hEB α)
  have hcard_b : ((Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB β γ)).image
      (blockLabel hq hb EB)).card ≤ uniformD1 q b hq hb :=
    le_trans Finset.card_image_le (card_blockNeighbors_le hq hb hEB β)
  have hnot_a : blockLabel hq hb EB α ∉
      (Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB α γ)).image
        (blockLabel hq hb EB) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨γ, hγ, heq⟩
    rcases hγ.2.2 with ⟨ℓ, _, hℓ, _, _, _, _, hℓne, _⟩
    exact blockLabel_ne_of_diff_in_EB hq hb hEB hℓ hℓne.symm heq
  have hnot_b : blockLabel hq hb EB β ∉
      (Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB β γ)).image
        (blockLabel hq hb EB) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨γ, hγ, heq⟩
    rcases hγ.2.2 with ⟨ℓ, _, hℓ, _, _, _, _, hℓne, _⟩
    exact blockLabel_ne_of_diff_in_EB hq hb hEB hℓ hℓne.symm heq
  have hb_in_a : blockLabel hq hb EB β ∈
      (Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB α γ)).image
        (blockLabel hq hb EB) :=
    Finset.mem_image.mpr ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have ha_in_b : blockLabel hq hb EB α ∈
      (Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB β γ)).image
        (blockLabel hq hb EB) :=
    Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockAdj_symm hadj⟩, rfl⟩
  have hlin_a := linial_color_reduction hP'.1 hP'.2.1 hcard_a hnot_a
  have hlin_b := linial_color_reduction hP'.1 hP'.2.1 hcard_b hnot_b
  have hpair_ne := hlin_a.2.2 _ hb_in_a _ hcard_b hnot_b ha_in_b
  intro heq
  apply hpair_ne
  dsimp only [blockColor] at heq
  haveI : NeZero (P' ^ 2) := ⟨pow_ne_zero 2 hP'.1.ne_zero⟩
  have hval := congr_arg ZMod.val heq
  have h1a := hlin_a.1; have h2a := hlin_a.2.1
  have h1b := hlin_b.1; have h2b := hlin_b.2.1
  rw [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hval
  ext
  · by_contra hne1; rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
  · have hfst : (linialColorFromLabels P' (blockLabel hq hb EB α)
        ((Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB α γ)).image
          (blockLabel hq hb EB))).1 =
      (linialColorFromLabels P' (blockLabel hq hb EB β)
        ((Finset.univ.filter (fun γ : Word q lenB => blockAdj (b := b) EB β γ)).image
          (blockLabel hq hb EB))).1 := by
      by_contra hne1; rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
    nlinarith

end BlockColoring

section PartitionAndSyndrome

/-- Sorted cut points `0 = c_0 < c_1 < ... < c_K = n` determined by `M ⊆ [0, n)`. -/
noncomputable def segCuts (n : ℕ) (M : Finset ℕ) : List ℕ :=
  (insert 0 (insert n M)).sort (· ≤ ·)

/-- Block endpoint segment indices `(s_lo, s_hi)` for Partition 1 (`offset = 0`, blocks of 20)
    or Partition 2 (`offset = 10`, initial partial block `[0, min K 10)` then blocks of 20). -/
def part1Blocks (K : ℕ) : List (ℕ × ℕ) :=
  (List.range ((K + 19) / 20)).map (fun idx => (20 * idx, min K (20 * (idx + 1))))

def part2Blocks (K : ℕ) : List (ℕ × ℕ) :=
  if K = 0 then []
  else (0, min K 10) ::
    (List.range ((K - 10 + 19) / 20)).map (fun idx => (10 + 20 * idx, min K (10 + 20 * (idx + 1))))

/-- Color of a single block `(s_lo, s_hi)` given `cuts` and word `x : Word q n`. -/
noncomputable def evalBlockColor {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (cuts : List ℕ) (x : Word q n) (blk : ℕ × ℕ) : ZMod ((uniformP' q b hq hb) ^ 2) :=
  let lo := cuts.getD blk.1 0
  let hi := cuts.getD blk.2 n
  let lenB := hi - lo
  let bnds := (List.range (blk.2 - blk.1 + 1)).map (fun t => cuts.getD (blk.1 + t) hi - lo)
  let EB := blockBoundarySet q b lenB hq hb bnds
  let α : Word q lenB := fun i => if h : lo + i.val < n then x ⟨lo + i.val, h⟩ else ⟨0, by omega⟩
  blockColor hq hb EB α

/-- Partition checksums for Partition 1 and Partition 2. -/
noncomputable def part1Checksum {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) :
    ZMod ((uniformP' q b hq hb) ^ 2) :=
  let cuts := segCuts n (markerSet hq hb x)
  ((part1Blocks (cuts.length - 1)).map (evalBlockColor hq hb cuts x)).sum

noncomputable def part2Checksum {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) :
    ZMod ((uniformP' q b hq hb) ^ 2) :=
  let cuts := segCuts n (markerSet hq hb x)
  ((part2Blocks (cuts.length - 1)).map (evalBlockColor hq hb cuts x)).sum

/-- The syndrome space `𝒮(q, b, n)` for Theorem 4. -/
def UniformSyndromeSpace (q b n : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : Type :=
  (ZMod 21 × ZMod (350 * n + 1) × (Fin 309 → ZMod (markerRecoveryPrime b hb))) ×
  (Fin b → ZMod q) ×
  ZMod ((uniformP' q b hq hb) ^ 2) ×
  ZMod ((uniformP' q b hq hb) ^ 2)

noncomputable instance instFintypeUniformSyndromeSpace (q b n : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) :
    Fintype (UniformSyndromeSpace q b n hq hb) := by
  unfold UniformSyndromeSpace
  haveI : NeZero (markerRecoveryPrime b hb) := ⟨(markerRecoveryPrime_spec hb).1.ne_zero⟩
  haveI : NeZero ((uniformP' q b hq hb) ^ 2) := ⟨pow_ne_zero 2 (uniformP'_spec hq hb).1.ne_zero⟩
  haveI : NeZero q := ⟨by omega⟩
  infer_instance

noncomputable instance instDecidableEqUniformSyndromeSpace (q b n : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) :
    DecidableEq (UniformSyndromeSpace q b n hq hb) :=
  Classical.decEq _

/-- The uniform $q$-ary variable-length burst syndrome `S(x)`. -/
noncomputable def uniformSyndrome {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) :
    UniformSyndromeSpace q b n hq hb :=
  (phiM hq hb x, globalColSums b x, part1Checksum hq hb x, part2Checksum hq hb x)

/-- **Theorem 4 (Syndrome Size Bound, with explicit `C_0 = 1026`).**
    For `q ≥ 2` and `1 ≤ b ≤ n`,
    `|𝒮| = 21(350n + 1) F^{309} q^b (P')^4 ≤ n q^b (1026 b d)^{373}`. -/
theorem uniform_syndrome_size {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hbn : b ≤ n) :
    let F := markerRecoveryPrime b hb
    let P' := uniformP' q b hq hb
    let d := bitWidth q
    Fintype.card (UniformSyndromeSpace q b n hq hb) =
      21 * (350 * n + 1) * F ^ 309 * q ^ b * P' ^ 4 ∧
    Fintype.card (UniformSyndromeSpace q b n hq hb) ≤
      n * q ^ b * (1026 * b * d) ^ 373 := by
  intro F P' d
  have hF := markerRecoveryPrime_spec hb
  have hP' := uniformP'_spec hq hb
  have hd := bitWidth_pos hq
  haveI : NeZero F := ⟨hF.1.ne_zero⟩
  haveI : NeZero (P' ^ 2) := ⟨pow_ne_zero 2 hP'.1.ne_zero⟩
  haveI : NeZero q := ⟨by omega⟩
  have hcard : Fintype.card (UniformSyndromeSpace q b n hq hb) =
      21 * (350 * n + 1) * F ^ 309 * q ^ b * P' ^ 4 := by
    have heq : Fintype.card (UniformSyndromeSpace q b n hq hb) =
        Fintype.card ((ZMod 21 × ZMod (350 * n + 1) × (Fin 309 → ZMod F)) ×
          (Fin b → ZMod q) × ZMod (P' ^ 2) × ZMod (P' ^ 2)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [heq]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have hn1 : 1 ≤ n := by omega
  have h1 : 21 * (350 * n + 1) ≤ 7371 * n := by omega
  have h2 : F ^ 309 ≤ (2600 * b) ^ 309 := Nat.pow_le_pow_left hF.2.2 309
  have h3 : P' ^ 4 ≤ (4 * 134589 ^ 3 * b ^ 16 * d ^ 7) ^ 4 := Nat.pow_le_pow_left hP'.2.2 4
  have h4 : d ^ 28 ≤ d ^ 373 := Nat.pow_le_pow_right hd (by omega)
  have hconst := certified_const_1026
  calc 21 * (350 * n + 1) * F ^ 309 * q ^ b * P' ^ 4
      ≤ (7371 * n) * (2600 * b) ^ 309 * q ^ b * (4 * 134589 ^ 3 * b ^ 16 * d ^ 7) ^ 4 := by
        gcongr
    _ = (7371 * 2600 ^ 309 * (4 * 134589 ^ 3) ^ 4) * (n * q ^ b * b ^ 373 * d ^ 28) := by ring
    _ ≤ 1026 ^ 373 * (n * q ^ b * b ^ 373 * d ^ 373) := by
        exact Nat.mul_le_mul hconst (Nat.mul_le_mul_left _ h4)
    _ = n * q ^ b * (1026 * b * d) ^ 373 := by ring

/-- Helper: if two maps agree on all elements of a `Nodup` list except `a ∈ L` and have equal
    sums, then they agree at `a` too. -/
lemma eq_of_list_sum_map_eq {α β : Type*} [AddCommGroup β] {L : List α} (hnd : L.Nodup)
    {f g : α → β} {a : α} (ha : a ∈ L) (hother : ∀ x ∈ L, x ≠ a → f x = g x)
    (hsum : (L.map f).sum = (L.map g).sum) : f a = g a := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons] at hsum
    rw [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · have hxs : xs.map f = xs.map g := by
        refine List.map_congr_left fun y hy => hother y (List.mem_cons_of_mem _ hy) (fun heq => hnd.1 (heq ▸ hy))
      rw [hxs] at hsum
      exact add_right_cancel hsum
    · have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hmem)
      have hfx : f x = g x := hother x List.mem_cons_self hxa
      rw [hfx] at hsum
      exact ih hnd.2 hmem (fun y hy => hother y (List.mem_cons_of_mem _ hy)) (add_left_cancel hsum)

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (Deletion Correctness).**
    Every syndrome class of `uniformSyndrome hq hb` corrects any single burst of `1 ≤ s ≤ b`
    deletions. -/
theorem uniform_syndrome_deletion_correct {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hbn : b ≤ n)
    {s : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ b) {x z : Word q n}
    (hS : uniformSyndrome hq hb x = uniformSyndrome hq hb z)
    (hshared : ∃ y : Word q (n - s), y ∈ burstDelBall s x ∧ y ∈ burstDelBall s z) :
    x = z := by
  by_contra hxz
  -- Step 1: `M(x) = M(z)` by Lemma 6 (`marker_recovery`)!
  unfold uniformSyndrome at hS
  have hphi : phiM hq hb x = phiM hq hb z := congr_arg Prod.fst hS
  have hcol : globalColSums b x = globalColSums b z := congr_arg (fun t => t.2.1) hS
  have hp1 : part1Checksum hq hb x = part1Checksum hq hb z := congr_arg (fun t => t.2.2.1) hS
  have hp2 : part2Checksum hq hb x = part2Checksum hq hb z := congr_arg (fun t => t.2.2.2) hS
  have hM : markerSet hq hb x = markerSet hq hb z :=
    marker_recovery hq hb hs1 hsb hbn hshared hphi
  -- WLOG `p ≤ r`
  rcases hshared with ⟨y, hyx, hyz⟩
  rw [mem_burstDelBall (by omega)] at hyx hyz
  rcases hyx with ⟨p, hp, hpx⟩
  rcases hyz with ⟨r, hr, hrz⟩
  suffices hWLOG : ∀ {x1 z1 : Word q n} {p1 r1 : ℕ}
      (hx1z1 : x1 ≠ z1) (hM1 : markerSet hq hb x1 = markerSet hq hb z1)
      (hcol1 : globalColSums b x1 = globalColSums b z1)
      (hp1_1 : part1Checksum hq hb x1 = part1Checksum hq hb z1)
      (hp2_1 : part2Checksum hq hb x1 = part2Checksum hq hb z1)
      (hp1 : p1 + s ≤ n) (hr1 : r1 + s ≤ n) (hpr : p1 ≤ r1)
      (heq : burstDelete s x1 p1 hp1 = burstDelete s z1 r1 hr1), False by
    by_cases hpr : p ≤ r
    · exact hWLOG hxz hM hcol hp1 hp2 hp hr hpr (hpx.trans hrz.symm)
    · exact hWLOG (Ne.symm hxz) hM.symm hcol.symm hp1.symm hp2.symm hr hp (by omega) (hrz.trans hpx.symm)
  intro x1 z1 p1 r1 hx1z1 hM1 hcol1 hp1_1 hp2_1 hp1 hr1 hpr heq
  let Mx := markerSet hq hb x1
  let y1 := burstDelete s x1 p1 hp1
  -- Step 2: No mark of `Mx` lies in `[p1 + 8b, r1 - 8b)`!
  have hno_mid : ∀ i ∈ Mx, ¬ (p1 + 8 * b ≤ i ∧ i + 8 * b < r1) := by
    intro i hi ⟨h1, h2⟩
    have hiz : i ∈ markerSet hq hb z1 := hM1 ▸ hi
    have hiy : i ∈ markerSet hq hb y1 := by
      have hiff := marker_deletion_invariance_left hq hb hs1 hsb z1 r1 hr1 h2
      rw [← heq] at hiff
      exact hiff.mp hiz
    have hisx : i + s ∈ Mx := by
      have hiff := marker_deletion_invariance_right hq hb hs1 hsb x1 p1 hp1 (i := i + s) (by omega)
      simp only [Nat.add_sub_cancel] at hiff
      exact hiff.mpr hiy
    have hsp := marker_spacing hq hb x1 hi hisx (by omega)
    omega
  -- Step 3: Therefore `|Mx ∩ [p1, r1 + s)| ≤ 4 + 5 = 9`!
  have hmarks_in_interval : (Mx.filter (fun i => p1 ≤ i ∧ i < r1 + s)).card ≤ 9 := by
    have hsub : Mx.filter (fun i => p1 ≤ i ∧ i < r1 + s) ⊆
        Mx.filter (fun i => p1 ≤ i ∧ i < p1 + 8 * b) ∪
        Mx.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + s) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
      by_cases h1 : i < p1 + 8 * b
      · left; exact ⟨hi.1, hi.2.1, h1⟩
      · right
        have hnot := hno_mid i hi.1
        exact ⟨hi.1, by omega, hi.2.2⟩
    have hc1 : (Mx.filter (fun i => p1 ≤ i ∧ i < p1 + 8 * b)).card ≤ 4 := by
      have h := card_separated_inter_Ico (S := Mx) (d := 2 * b + 1) (by omega)
        (fun a ha c hc hne => marker_spacing hq hb x1 ha hc hne) p1 (p1 + 8 * b)
      have hlen : (p1 + 8 * b) - p1 = 8 * b := by omega
      by_contra hgt
      have hmul := Nat.mul_le_mul_right (2 * b + 1)
        (show 5 ≤ (Mx.filter (fun i => p1 ≤ i ∧ i < p1 + 8 * b)).card by omega)
      omega
    have hc2 : (Mx.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + s)).card ≤ 5 := by
      have h := card_separated_inter_Ico (S := Mx) (d := 2 * b + 1) (by omega)
        (fun a ha c hc hne => marker_spacing hq hb x1 ha hc hne) (r1 - 8 * b) (r1 + s)
      have hlen : (r1 + s) - (r1 - 8 * b) ≤ 9 * b := by omega
      by_contra hgt
      have hmul := Nat.mul_le_mul_right (2 * b + 1)
        (show 6 ≤ (Mx.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + s)).card by omega)
      omega
    calc (Mx.filter (fun i => p1 ≤ i ∧ i < r1 + s)).card
        ≤ (Mx.filter (fun i => p1 ≤ i ∧ i < p1 + 8 * b) ∪
           Mx.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + s)).card := Finset.card_le_card hsub
      _ ≤ (Mx.filter (fun i => p1 ≤ i ∧ i < p1 + 8 * b)).card +
          (Mx.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + s)).card := Finset.card_union_le _ _
      _ ≤ 9 := by omega
  -- Step 4: Find first and last mismatch `ℓ ≤ u` of `(x1, z1)`, noting `[ℓ, u] ⊆ [p1, r1 + s)`!
  have hex_diff : ∃ i : Fin n, x1 i ≠ z1 i := by
    by_contra h; push_neg at h; exact hx1z1 (funext h)
  let diffS : Finset (Fin n) := Finset.univ.filter (fun i => x1 i ≠ z1 i)
  have hdiff_ne : diffS.Nonempty := by
    rcases hex_diff with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let ℓFin := diffS.min' hdiff_ne
  let uFin := diffS.max' hdiff_ne
  have hℓ_ne : x1 ℓFin ≠ z1 ℓFin := (Finset.mem_filter.mp (Finset.min'_mem diffS hdiff_ne)).2
  have hu_ne : x1 uFin ≠ z1 uFin := (Finset.mem_filter.mp (Finset.max'_mem diffS hdiff_ne)).2
  have hℓu : ℓFin.val ≤ uFin.val := Finset.min'_le diffS uFin (Finset.max'_mem diffS hdiff_ne)
  have hℓ_first : ∀ r (hr : r < ℓFin.val), x1 ⟨r, by omega⟩ = z1 ⟨r, by omega⟩ := by
    intro r hr; by_contra hne
    have hmem : (⟨r, by omega⟩ : Fin n) ∈ diffS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : ℓFin ≤ ⟨r, by omega⟩ := Finset.min'_le diffS ⟨r, by omega⟩ hmem
    have : ℓFin.val ≤ r := hle
    omega
  have hu_last : ∀ r (hr : uFin.val < r) (hrn : r < n), x1 ⟨r, hrn⟩ = z1 ⟨r, hrn⟩ := by
    intro r hr hrn; by_contra hne
    have hmem : (⟨r, hrn⟩ : Fin n) ∈ diffS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : ⟨r, hrn⟩ ≤ uFin := Finset.le_max' diffS ⟨r, hrn⟩ hmem
    have : r ≤ uFin.val := hle
    omega
  have hp_le_ℓ : p1 ≤ ℓFin.val := by
    by_contra hlt; push_neg at hlt
    have hv := congr_fun heq ⟨ℓFin.val, by omega⟩
    simp only [burstDelete, hlt, show ℓFin.val < r1 by omega, ↓reduceDIte] at hv
    exact hℓ_ne hv
  have hu_lt_rs : uFin.val < r1 + s := by
    by_contra hge; push_neg at hge
    have hv := congr_fun heq ⟨uFin.val - s, by omega⟩
    simp only [burstDelete, show ¬ (uFin.val - s < p1) by omega,
      show ¬ (uFin.val - s < r1) by omega, ↓reduceDIte] at hv
    have hidx : (⟨uFin.val - s + s, by omega⟩ : Fin n) = uFin := by ext; dsimp; omega
    rw [hidx] at hv
    exact hu_ne hv
  have hshift_xz : ∀ i (hi1 : ℓFin.val ≤ i) (hi2 : i + s ≤ uFin.val),
      z1 ⟨i, by omega⟩ = x1 ⟨i + s, by omega⟩ := by
    intro i hi1 hi2
    have hv := congr_fun heq ⟨i, by omega⟩
    simp only [burstDelete, show ¬ (i < p1) by omega, show i < r1 by omega, ↓reduceDIte] at hv
    exact hv.symm
  -- Step 5: Analyze `cuts = segCuts n Mx` and find a single block `blk` in Partition 1 or Partition 2
  -- containing `[p1, r1 + s)` (hence `[ℓFin.val, uFin.val]`)!
  let cuts := segCuts n Mx
  have hcuts_pw : cuts.Pairwise (· < ·) := by
    have h1 : cuts.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have h2 : cuts.Nodup := Finset.sort_nodup _ (· ≤ ·)
    rw [List.pairwise_iff_getElem] at h1 ⊢
    intro i j hi hj hij
    have hle := h1 i j hi hj hij
    have hne : cuts[i] ≠ cuts[j] := fun heq' => by
      have := (List.Nodup.getElem_inj_iff h2).mp heq'; omega
    omega
  have h0_mem : 0 ∈ cuts := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self _ _)
  have hn_mem : n ∈ cuts :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcuts_le_n : ∀ c ∈ cuts, c ≤ n := by
    intro c hc
    dsimp only [cuts, segCuts] at hc
    rw [Finset.mem_sort] at hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | hcM
    · omega
    · exact le_rfl
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hcM).1; omega
  have hcuts_len_ge2 : 2 ≤ cuts.length := by
    have hsub : ({0, n} : Finset ℕ) ⊆ insert 0 (insert n Mx) := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; rfl
      · right; left; rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega : (0 : ℕ) ≠ n)] at hc
    dsimp only [cuts, segCuts]
    rw [Finset.length_sort]; exact hc
  let K := cuts.length - 1
  have hK_pos : 1 ≤ K := by omega
  have hcuts_0 : cuts[0]'(by omega) = 0 := by
    by_contra hne
    rw [List.mem_iff_getElem] at h0_mem
    rcases h0_mem with ⟨idx, hidx, hget⟩
    have hpos : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := Nat.eq_zero_of_not_pos h0
      subst hidx0; exact hne hget
    rw [List.pairwise_iff_getElem] at hcuts_pw
    have := hcuts_pw 0 idx (by omega) hidx hpos
    omega
  have hcuts_K : cuts[K]'(by omega) = n := by
    by_contra hne
    rw [List.mem_iff_getElem] at hn_mem
    rcases hn_mem with ⟨idx, hidx, hget⟩
    have hlt : idx < K := by
      by_contra hge
      have hidxK : idx = K := by omega
      subst hidxK; exact hne hget
    rw [List.pairwise_iff_getElem] at hcuts_pw
    have := hcuts_pw idx K hidx (by omega) hlt
    have hle := hcuts_le_n (cuts[K]'(by omega)) (List.getElem_mem _)
    omega
  let Slo := (Finset.range K).filter (fun t => cuts.getD t 0 ≤ p1)
  let Shi := (Finset.range K).filter (fun t => cuts.getD t 0 < r1 + s)
  have h0_in_Slo : 0 ∈ Slo := by
    simp only [Slo, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega : 0 < cuts.length), hcuts_0]
    exact Nat.zero_le _
  have h0_in_Shi : 0 ∈ Shi := by
    simp only [Shi, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega : 0 < cuts.length), hcuts_0]
    omega
  let t_lo := Slo.max' ⟨0, h0_in_Slo⟩
  let t_hi := Shi.max' ⟨0, h0_in_Shi⟩
  have ht_lo_lt : t_lo < K := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Slo _)).1
  have ht_hi_lt : t_hi < K := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Shi _)).1
  have ht_lo_le_hi : t_lo ≤ t_hi := by
    have hmem : t_lo ∈ Shi := by
      have h := Finset.mem_filter.mp (Finset.max'_mem Slo ⟨0, h0_in_Slo⟩)
      have h2 : cuts.getD t_lo 0 ≤ p1 := h.2
      exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
    exact Finset.le_max' Shi t_lo hmem
  have hcuts_lo : cuts[t_lo]'(by omega) ≤ p1 := by
    have h := (Finset.mem_filter.mp (Finset.max'_mem Slo ⟨0, h0_in_Slo⟩)).2
    rwa [List.getD_eq_getElem _ _ (by omega)] at h
  have hcuts_hi : r1 + s ≤ cuts[t_hi + 1]'(by omega) := by
    by_cases hlast : t_hi + 1 = K
    · have : cuts[t_hi + 1]'(by omega) = n := by
        have h' := hcuts_K; convert h' using 2
      omega
    · by_contra hlt; push_neg at hlt
      have hmem : t_hi + 1 ∈ Shi := by
        simp only [Shi, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rwa [List.getD_eq_getElem _ _ (by omega)]
      have := Finset.le_max' Shi (t_hi + 1) hmem
      omega
  have ht_diff_le : t_hi - t_lo ≤ 9 := by
    let Tmid := Finset.Ioc t_lo t_hi
    have hinj : Set.InjOn (fun t => cuts.getD t 0) (Tmid : Set ℕ) := by
      intro a ha b' hb' heq'
      simp only [Tmid, Finset.mem_coe, Finset.mem_Ioc] at ha hb'
      dsimp only at heq'
      have ha_len : a < cuts.length := by omega
      have hb_len : b' < cuts.length := by omega
      rw [List.getD_eq_getElem _ _ ha_len, List.getD_eq_getElem _ _ hb_len] at heq'
      exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ (· ≤ ·))).mp heq'
    have hmaps : Tmid.image (fun t => cuts.getD t 0) ⊆ Mx.filter (fun i => p1 ≤ i ∧ i < r1 + s) := by
      intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨t, ht, rfl⟩
      simp only [Tmid, Finset.mem_Ioc] at ht
      rw [List.getD_eq_getElem _ _ (by omega)]
      have hc_gt_p : p1 < cuts[t]'(by omega) := by
        by_contra hle; push_neg at hle
        have hmem : t ∈ Slo := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rwa [List.getD_eq_getElem _ _ (by omega)]⟩
        have := Finset.le_max' Slo t hmem; omega
      have hc_lt_rs : cuts[t]'(by omega) < r1 + s := by
        have hth : cuts.getD t_hi 0 < r1 + s := (Finset.mem_filter.mp (Finset.max'_mem Shi ⟨0, h0_in_Shi⟩)).2
        rw [List.getD_eq_getElem _ _ (by omega)] at hth
        by_cases heq' : t = t_hi
        · subst heq'; exact hth
        · rw [List.pairwise_iff_getElem] at hcuts_pw
          have := hcuts_pw t t_hi (by omega) (by omega) (by omega)
          omega
      have hc_in_M : cuts[t]'(by omega) ∈ Mx := by
        have hmem := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : t < cuts.length))
        simp only [Finset.mem_insert] at hmem
        rcases hmem with h0 | hn | hM_in
        · omega
        · omega
        · exact hM_in
      exact Finset.mem_filter.mpr ⟨hc_in_M, by omega, hc_lt_rs⟩
    have hc_le : Tmid.card ≤ 9 := by
      calc Tmid.card = (Tmid.image (fun t => cuts.getD t 0)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Mx.filter (fun i => p1 ≤ i ∧ i < r1 + s)).card := Finset.card_le_card hmaps
        _ ≤ 9 := hmarks_in_interval
    rwa [Nat.card_Ioc] at hc_le
  have hcuts_mono : ∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i ≤ j → cuts[i]'hi ≤ cuts[j]'hj := by
    intro i j hi hj hij
    by_cases heq' : i = j
    · subst heq'; exact le_rfl
    · rw [List.pairwise_iff_getElem] at hcuts_pw
      exact le_of_lt (hcuts_pw i j hi hj (by omega))
  -- Step 6: Pick the covering partition (Partition 1 if `t_lo % 20 ≤ 10`, else Partition 2)
  have hcover : ∃ (blks : List (ℕ × ℕ)),
      blks.Nodup ∧
      ((blks.map (evalBlockColor hq hb cuts x1)).sum =
       (blks.map (evalBlockColor hq hb cuts z1)).sum) ∧
      (∃ blk ∈ blks,
        blk.1 ≤ t_lo ∧ t_hi + 1 ≤ blk.2 ∧ blk.2 ≤ K ∧ blk.2 - blk.1 ≤ 20 ∧
        (∀ blk' ∈ blks, blk' ≠ blk →
          cuts.getD blk'.2 n ≤ cuts.getD blk.1 0 ∨ cuts.getD blk.2 n ≤ cuts.getD blk'.1 0)) := by
    by_cases hmod : t_lo % 20 ≤ 10
    · let idx0 := t_lo / 20
      let blk0 := (20 * idx0, min K (20 * (idx0 + 1)))
      have hdiv0 := Nat.div_add_mod t_lo 20
      have h20_le : 20 * idx0 ≤ t_lo := by dsimp [idx0]; omega
      have h20_lt : 20 * idx0 < cuts.length := by omega
      refine ⟨part1Blocks K, ?_, ?_, blk0, ?_, h20_le, ?_, Nat.min_le_left _ _, by dsimp [blk0]; omega, ?_⟩
      · unfold part1Blocks
        exact List.nodup_range.map (fun a b' h => by have := congr_arg Prod.fst h; omega)
      · have h1 := hp1_1
        simp only [part1Checksum, segCuts, ← hM1] at h1
        exact h1
      · unfold part1Blocks
        refine List.mem_map.mpr ⟨idx0, List.mem_range.mpr ?_, rfl⟩
        dsimp [idx0]; omega
      · dsimp [blk0, idx0]; omega
      · intro blk' hblk' hne
        unfold part1Blocks at hblk'
        rw [List.mem_map] at hblk'
        rcases hblk' with ⟨idx', hidx', rfl⟩
        have hidx'_lt : idx' < (K + 19) / 20 := List.mem_range.mp hidx'
        have hidx_ne : idx' ≠ idx0 := fun h => hne (by subst h; rfl)
        dsimp only [blk0]
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · left
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h20_lt]
          exact hcuts_mono _ _ (by omega) h20_lt (by omega)
        · right
          have h20'_lt : 20 * idx' < cuts.length := by omega
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h20'_lt]
          exact hcuts_mono _ _ (by omega) h20'_lt (by omega)
    · have ht_lo_ge10 : 10 ≤ t_lo := by omega
      let idx0 := (t_lo - 10) / 20
      let blk0 := (10 + 20 * idx0, min K (10 + 20 * (idx0 + 1)))
      have hdiv0 := Nat.div_add_mod (t_lo - 10) 20
      have h10_le : 10 + 20 * idx0 ≤ t_lo := by dsimp [idx0]; omega
      have h10_lt : 10 + 20 * idx0 < cuts.length := by omega
      refine ⟨part2Blocks K, ?_, ?_, blk0, ?_, h10_le, ?_, Nat.min_le_left _ _, by dsimp [blk0]; omega, ?_⟩
      · unfold part2Blocks
        rw [if_neg (by omega), List.nodup_cons]
        refine ⟨?_, List.nodup_range.map (fun a b' h => by have := congr_arg Prod.fst h; omega)⟩
        simp only [List.mem_map, List.mem_range, not_exists, not_and]
        intro idx _ h; have := congr_arg Prod.fst h; omega
      · have h2 := hp2_1
        simp only [part2Checksum, segCuts, ← hM1] at h2
        exact h2
      · unfold part2Blocks
        rw [if_neg (by omega)]
        apply List.mem_cons_of_mem
        refine List.mem_map.mpr ⟨idx0, List.mem_range.mpr ?_, rfl⟩
        dsimp [idx0]; omega
      · have hmod2 : (t_lo - 10) % 20 ≤ 9 := by omega
        dsimp [blk0, idx0]; omega
      · intro blk' hblk' hne
        unfold part2Blocks at hblk'
        rw [if_neg (by omega), List.mem_cons] at hblk'
        dsimp only [blk0]
        rcases hblk' with rfl | hmem_tail
        · left
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h10_lt]
          exact hcuts_mono _ _ (by omega) h10_lt (by omega)
        · rw [List.mem_map] at hmem_tail
          rcases hmem_tail with ⟨idx', hidx', rfl⟩
          have hidx'_lt : idx' < (K - 10 + 19) / 20 := List.mem_range.mp hidx'
          have hidx_ne : idx' ≠ idx0 := fun h => hne (by subst h; rfl)
          rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
          · left
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h10_lt]
            exact hcuts_mono _ _ (by omega) h10_lt (by omega)
          · right
            have h10'_lt : 10 + 20 * idx' < cuts.length := by omega
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h10'_lt]
            exact hcuts_mono _ _ (by omega) h10'_lt (by omega)
  -- Step 7: Cancel all other blocks and derive contradiction with `blockColor_ne_of_adj`!
  rcases hcover with ⟨blks, hblks_nd, hsum_eq, blk, hblk_mem, hblk1, hblk2, hblkK, hblk_len, hblk_disj⟩
  let lo := cuts.getD blk.1 0
  let hi := cuts.getD blk.2 n
  have hlo_eq : lo = cuts[blk.1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hhi_eq : hi = cuts[blk.2]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hlo_le_p : lo ≤ p1 := by
    rw [hlo_eq]
    exact le_trans (hcuts_mono blk.1 t_lo (by omega) (by omega) hblk1) hcuts_lo
  have hrs_le_hi : r1 + s ≤ hi := by
    rw [hhi_eq]
    exact le_trans hcuts_hi (hcuts_mono (t_hi + 1) blk.2 (by omega) (by omega) hblk2)
  have hhi_le_n : hi ≤ n := by rw [hhi_eq]; exact hcuts_le_n _ (List.getElem_mem _)
  have hother_eq : ∀ blk' ∈ blks, blk' ≠ blk →
      evalBlockColor hq hb cuts x1 blk' = evalBlockColor hq hb cuts z1 blk' := by
    intro blk' hmem' hne'
    have hdisj := hblk_disj blk' hmem' hne'
    dsimp only [evalBlockColor]
    congr 1
    funext i
    split_ifs with hlt
    · rcases hdisj with hleft | hright
      · exact hℓ_first _ (by omega)
      · exact hu_last _ (by omega) hlt
    · rfl
  have hblk_col_eq : evalBlockColor hq hb cuts x1 blk = evalBlockColor hq hb cuts z1 blk :=
    eq_of_list_sum_map_eq hblks_nd hblk_mem hother_eq hsum_eq
  -- Set up block restrictions `α = x1|_blk`, `β = z1|_blk`, and show `blockAdj EB α β`!
  let lenB := hi - lo
  let bnds := (List.range (blk.2 - blk.1 + 1)).map (fun t => cuts.getD (blk.1 + t) hi - lo)
  let EB := blockBoundarySet q b lenB hq hb bnds
  let α : Word q lenB := fun i => if h : lo + i.val < n then x1 ⟨lo + i.val, h⟩ else ⟨0, by omega⟩
  let β : Word q lenB := fun i => if h : lo + i.val < n then z1 ⟨lo + i.val, h⟩ else ⟨0, by omega⟩
  have hEB_card : EB.card ≤ uniformJ q b hq hb :=
    card_blockBoundarySet_le hq hb (by simp [bnds]; omega)
  have hα_val : ∀ i : Fin lenB, α i = x1 ⟨lo + i.val, by omega⟩ := fun i => by
    simp [α, show lo + i.val < n by omega]
  have hβ_val : ∀ i : Fin lenB, β i = z1 ⟨lo + i.val, by omega⟩ := fun i => by
    simp [β, show lo + i.val < n by omega]
  let ℓB : Fin lenB := ⟨ℓFin.val - lo, by omega⟩
  let uB : Fin lenB := ⟨uFin.val - lo, by omega⟩
  have hℓB_ne : α ℓB ≠ β ℓB := by
    rw [hα_val, hβ_val]
    have hidx : (⟨lo + ℓB.val, by omega⟩ : Fin n) = ℓFin := by ext; dsimp [ℓB]; omega
    rwa [hidx]
  have huB_ne : α uB ≠ β uB := by
    rw [hα_val, hβ_val]
    have hidx : (⟨lo + uB.val, by omega⟩ : Fin n) = uFin := by ext; dsimp [uB]; omega
    rwa [hidx]
  -- Block-relative column sums of `α` and `β` agree!
  have hcs_B : globalColSums b α = globalColSums b β := by
    funext j
    let jG : Fin b := ⟨(lo + j.val) % b, Nat.mod_lt _ (by omega)⟩
    have hG := congr_fun hcol1 jG
    simp only [globalColSums] at hG ⊢
    -- Split `Fin n` indices with `i % b = jG` into `lo ≤ i < hi` and outside `[lo, hi)`
    let Sx := Finset.univ.filter (fun i : Fin n => i.val % b = jG.val)
    let Sin := Sx.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)
    let Sout := Sx.filter (fun i : Fin n => ¬ (lo ≤ i.val ∧ i.val < hi))
    have hpart : Sx = Sin ∪ Sout := by
      ext i; simp only [Sin, Sout, Finset.mem_union, Finset.mem_filter]
      by_cases h : lo ≤ i.val ∧ i.val < hi <;> simp [h]
    have hdisj : Disjoint Sin Sout := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    change ∑ i ∈ Sx, ((x1 i).val : ZMod q) = ∑ i ∈ Sx, ((z1 i).val : ZMod q) at hG
    rw [hpart, Finset.sum_union hdisj, Finset.sum_union hdisj] at hG
    have hout_eq : ∑ i ∈ Sout, ((x1 i).val : ZMod q) = ∑ i ∈ Sout, ((z1 i).val : ZMod q) := by
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hout := (Finset.mem_filter.mp hi').2
      by_cases hlt : i.val < lo
      · rw [hℓ_first i.val (by omega)]
      · rw [hu_last i.val (by omega) i.isLt]
    rw [hout_eq] at hG
    have hin_eq := add_right_cancel hG
    -- Biject `Fin lenB` (`r % b = j`) with `Sin` via `r ↦ lo + r`
    have hbij_x : ∑ r ∈ Finset.univ.filter (fun r : Fin lenB => r.val % b = j.val), ((α r).val : ZMod q) =
        ∑ i ∈ Sin, ((x1 i).val : ZMod q) := by
      refine Finset.sum_bij (fun r _ => (⟨lo + r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro r hr
        have hrmod : r.val % b = j.val := (Finset.mem_filter.mp hr).2
        simp only [Sin, Sx, Finset.mem_filter, Finset.mem_univ, true_and, jG]
        exact ⟨by rw [Nat.add_mod lo r.val, hrmod, Nat.add_mod lo j.val, Nat.mod_eq_of_lt j.isLt], by omega, by omega⟩
      · intro r1 _ r2 _ heq'; exact Fin.ext (by have := congr_arg Fin.val heq'; dsimp at this; omega)
      · intro i hi'
        simp only [Sin, Sx, Finset.mem_filter, Finset.mem_univ, true_and, jG] at hi'
        refine ⟨⟨i.val - lo, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_i : i.val = lo + (i.val - lo) := by omega
        have hmod := congr_arg (· % b) heq_i
        rw [hi'.1] at hmod
        -- `(lo + j) % b = (lo + (i - lo)) % b` with `j < b` implies `(i - lo) % b = j`!
        have hjlt := j.isLt
        have h1 : (lo % b + j.val) % b = (lo % b + (i.val - lo) % b) % b := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hjlt] using hmod
        have hlolt : lo % b < b := Nat.mod_lt _ (by omega)
        have hsublt : (i.val - lo) % b < b := Nat.mod_lt _ (by omega)
        by_cases ha : lo % b + j.val < b <;> by_cases hb' : lo % b + (i.val - lo) % b < b
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at h1; omega
        · rw [Nat.mod_eq_of_lt ha] at h1
          have hm : (lo % b + (i.val - lo) % b) % b = lo % b + (i.val - lo) % b - b := by
            have he : lo % b + (i.val - lo) % b = (lo % b + (i.val - lo) % b - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at h1; omega
        · rw [Nat.mod_eq_of_lt hb'] at h1
          have hm : (lo % b + j.val) % b = lo % b + j.val - b := by
            have he : lo % b + j.val = (lo % b + j.val - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at h1; omega
        · have hm1 : (lo % b + j.val) % b = lo % b + j.val - b := by
            have he : lo % b + j.val = (lo % b + j.val - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (lo % b + (i.val - lo) % b) % b = lo % b + (i.val - lo) % b - b := by
            have he : lo % b + (i.val - lo) % b = (lo % b + (i.val - lo) % b - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at h1; omega
      · intro r _; rw [hα_val]
    have hbij_z : ∑ r ∈ Finset.univ.filter (fun r : Fin lenB => r.val % b = j.val), ((β r).val : ZMod q) =
        ∑ i ∈ Sin, ((z1 i).val : ZMod q) := by
      refine Finset.sum_bij (fun r _ => (⟨lo + r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro r hr
        have hrmod : r.val % b = j.val := (Finset.mem_filter.mp hr).2
        simp only [Sin, Sx, Finset.mem_filter, Finset.mem_univ, true_and, jG]
        exact ⟨by rw [Nat.add_mod lo r.val, hrmod, Nat.add_mod lo j.val, Nat.mod_eq_of_lt j.isLt], by omega, by omega⟩
      · intro r1 _ r2 _ heq'; exact Fin.ext (by have := congr_arg Fin.val heq'; dsimp at this; omega)
      · intro i hi'
        simp only [Sin, Sx, Finset.mem_filter, Finset.mem_univ, true_and, jG] at hi'
        refine ⟨⟨i.val - lo, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_i : i.val = lo + (i.val - lo) := by omega
        have hmod := congr_arg (· % b) heq_i
        rw [hi'.1] at hmod
        have hjlt := j.isLt
        have h1 : (lo % b + j.val) % b = (lo % b + (i.val - lo) % b) % b := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hjlt] using hmod
        have hlolt : lo % b < b := Nat.mod_lt _ (by omega)
        have hsublt : (i.val - lo) % b < b := Nat.mod_lt _ (by omega)
        by_cases ha : lo % b + j.val < b <;> by_cases hb' : lo % b + (i.val - lo) % b < b
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at h1; omega
        · rw [Nat.mod_eq_of_lt ha] at h1
          have hm : (lo % b + (i.val - lo) % b) % b = lo % b + (i.val - lo) % b - b := by
            have he : lo % b + (i.val - lo) % b = (lo % b + (i.val - lo) % b - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at h1; omega
        · rw [Nat.mod_eq_of_lt hb'] at h1
          have hm : (lo % b + j.val) % b = lo % b + j.val - b := by
            have he : lo % b + j.val = (lo % b + j.val - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at h1; omega
        · have hm1 : (lo % b + j.val) % b = lo % b + j.val - b := by
            have he : lo % b + j.val = (lo % b + j.val - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (lo % b + (i.val - lo) % b) % b = lo % b + (i.val - lo) % b - b := by
            have he : lo % b + (i.val - lo) % b = (lo % b + (i.val - lo) % b - b) + b := by omega
            conv_lhs => rw [he]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at h1; omega
      · intro r _; rw [hβ_val]
    rw [hbij_x, hbij_z, hin_eq]
  -- `ℓB ∈ EB` and `uB ∈ EB` via Lemma 5(4) (`marker_mismatch_proximity`)!
  have hprox := marker_mismatch_proximity hq hb hM1 ℓFin.isLt uFin.isLt hℓ_ne hℓ_first hu_ne hu_last
  have hnear_to_EB : ∀ (pos : Fin lenB),
      (∃ m ∈ insert 0 (insert n Mx), Int.natAbs (((lo + pos.val : ℕ) : ℤ) - m) ≤ markerH q b hq hb + 4 * b) →
      pos ∈ EB := by
    intro pos ⟨m, hm, hdist⟩
    simp only [EB, blockBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0_in : 0 ∈ bnds := by
      refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_zero, List.getD_eq_getElem _ _ (by omega), hlo_eq, Nat.sub_self]
    have hlen_in : hi - lo ∈ bnds := by
      refine List.mem_map.mpr ⟨blk.2 - blk.1, List.mem_range.mpr (by omega), ?_⟩
      have : blk.1 + (blk.2 - blk.1) = blk.2 := by omega
      rw [this, List.getD_eq_getElem _ _ (by omega), hhi_eq]
    by_cases hlt : m < lo
    · exact ⟨0, h0_in, by omega⟩
    · by_cases hgt : hi < m
      · exact ⟨hi - lo, hlen_in, by omega⟩
      · -- `lo ≤ m ≤ hi`, so `m = cuts[t]` for some `blk.1 ≤ t ≤ blk.2`!
        have hm_cuts : m ∈ cuts := (Finset.mem_sort (· ≤ ·)).mpr hm
        rw [List.mem_iff_getElem] at hm_cuts
        rcases hm_cuts with ⟨t, ht, rfl⟩
        have ht1 : blk.1 ≤ t := by
          by_contra hlt'; push_neg at hlt'
          rw [List.pairwise_iff_getElem] at hcuts_pw
          have := hcuts_pw t blk.1 ht (by omega) hlt'
          omega
        have ht2 : t ≤ blk.2 := by
          by_contra hgt'; push_neg at hgt'
          rw [List.pairwise_iff_getElem] at hcuts_pw
          have := hcuts_pw blk.2 t (by omega) ht hgt'
          omega
        refine ⟨cuts[t]'ht - lo, ?_, by omega⟩
        refine List.mem_map.mpr ⟨t - blk.1, List.mem_range.mpr (by omega), ?_⟩
        have heq_t : blk.1 + (t - blk.1) = t := by omega
        rw [heq_t, List.getD_eq_getElem _ _ ht]
  have hℓB_in : ℓB ∈ EB := hnear_to_EB ℓB (by
    rcases hprox.1 with ⟨m, hm, hdist⟩
    exact ⟨m, hm, by dsimp [ℓB]; omega⟩)
  have huB_in : uB ∈ EB := hnear_to_EB uB (by
    rcases hprox.2 with ⟨m, hm, hdist⟩
    exact ⟨m, hm, by dsimp [uB]; omega⟩)
  -- Assemble `blockAdj (b := b) EB α β`!
  have hadj : blockAdj (b := b) EB α β := by
    refine ⟨fun heq' => hℓB_ne (congr_fun heq' ℓB), hcs_B, ℓB, uB, hℓB_in, huB_in, by dsimp [ℓB, uB]; omega,
      ?_, ?_, hℓB_ne, huB_ne, s, hs1, hsb, Or.inl ?_⟩
    · intro i hi'
      rw [hα_val, hβ_val]; exact hℓ_first (lo + i.val) (by dsimp [ℓB] at hi'; omega)
    · intro i hi'
      rw [hα_val, hβ_val]; exact hu_last (lo + i.val) (by dsimp [uB] at hi'; omega) (by omega)
    · intro i hi1 hi2
      rw [hβ_val, hα_val]
      have h := hshift_xz (lo + i) (by dsimp [ℓB] at hi1; omega) (by dsimp [uB] at hi2; omega)
      convert h using 2; ext; dsimp; omega
  exact blockColor_ne_of_adj hq hb hEB_card hadj hblk_col_eq

/-- **Theorem 4 (Insertion Correctness).**
    Every syndrome class of `uniformSyndrome hq hb` also corrects any single burst of
    `1 ≤ s ≤ b` insertions. -/
theorem uniform_syndrome_insertion_correct {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hbn : b ≤ n)
    {s : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ b) {x z : Word q n}
    (hS : uniformSyndrome hq hb x = uniformSyndrome hq hb z)
    {w : Word q (n + s)} {p r : ℕ}
    (hx : IsBurstInsertAt x w p) (hz : IsBurstInsertAt z w r) :
    x = z := by
  by_contra hxz
  suffices hWLOG : ∀ {x1 z1 : Word q n} {p1 r1 : ℕ},
      x1 ≠ z1 → uniformSyndrome hq hb x1 = uniformSyndrome hq hb z1 →
      IsBurstInsertAt x1 w p1 → IsBurstInsertAt z1 w r1 → p1 ≤ r1 → False by
    by_cases hpr : p ≤ r
    · exact hWLOG hxz hS hx hz hpr
    · exact hWLOG (Ne.symm hxz) hS.symm hz hx (by omega)
  intro x1 z1 p1 r1 hx1z1 hS1 hx1 hz1 hpr
  by_cases heq_pr : p1 = r1
  · subst heq_pr
    apply hx1z1
    funext i; rw [hx1.2 i, hz1.2 i]
  · have hlt_pr : p1 < r1 := by omega
    by_cases hdisj : p1 + s ≤ r1
    · -- Non-overlapping insertions: deleting `[r1 - s, r1)` from `x1` and `[p1, p1 + s)` from `z1`
      -- yields the same length-`(n - s)` word!
      have hcommon : burstDelete s x1 (r1 - s) (by have := hz1.1; omega) =
          burstDelete s z1 p1 (by have := hz1.1; omega) := by
        funext i
        simp only [burstDelete]
        split_ifs with h1 h2 h2
        · rw [hx1.2, hz1.2]; simp [h2, show i.val < r1 by omega]
        · rw [hx1.2, hz1.2]
          simp [show ¬ (i.val < p1) by omega, show i.val + s < r1 by omega]
        · exfalso; omega
        · rw [hx1.2, hz1.2]
          simp only [show ¬ (i.val + s < p1) by omega, show ¬ (i.val + s < r1) by omega, ↓reduceIte]
      have hshared : ∃ y : Word q (n - s), y ∈ burstDelBall s x1 ∧ y ∈ burstDelBall s z1 :=
        ⟨burstDelete s x1 (r1 - s) (by have := hz1.1; omega),
         burstDelete_mem_burstDelBall _ _ _,
         by rw [hcommon]; exact burstDelete_mem_burstDelBall _ _ _⟩
      exact hx1z1 (uniform_syndrome_deletion_correct hq hb hbn hs1 hsb hS1 hshared)
    · -- Overlapping insertions (`p1 < r1 < p1 + s`): let `t = r1 - p1 ∈ [1, s - 1]`.
      -- Deleting `[p1, p1 + t)` from `x1` and `[p1, p1 + t)` from `z1` gives the SAME word!
      let t := r1 - p1
      have ht1 : 1 ≤ t := by omega
      have htb : t ≤ b := by omega
      have hp1t : p1 + t ≤ n := by have := hz1.1; omega
      have hcommon : burstDelete t x1 p1 hp1t = burstDelete t z1 p1 hp1t := by
        funext i
        simp only [burstDelete]
        split_ifs with h1
        · rw [hx1.2, hz1.2]; simp [h1, show i.val < r1 by omega]
        · rw [hx1.2, hz1.2]
          simp only [show ¬ (i.val + t < p1) by omega, show ¬ (i.val + t < r1) by omega, ↓reduceIte]
      have hshared : ∃ y : Word q (n - t), y ∈ burstDelBall t x1 ∧ y ∈ burstDelBall t z1 :=
        ⟨burstDelete t x1 p1 hp1t,
         burstDelete_mem_burstDelBall _ _ _,
         by rw [hcommon]; exact burstDelete_mem_burstDelBall _ _ _⟩
      exact hx1z1 (uniform_syndrome_deletion_correct hq hb hbn ht1 htb hS1 hshared)

end PartitionAndSyndrome

section Corollary2

/-- **Corollary 2(1) (Uniform $q$-ary Variable-Length Redundancy Upper Bound).**
    For all `q ≥ 2` and `1 ≤ b ≤ n`, with `d = ⌈log₂ q⌉`,
    `r_{q,≤b}(n) ≤ b log₂ q + log₂ n + 373 log₂ (1026 b d)`. -/
theorem uniform_asymptotics_part1 {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hbn : b ≤ n) :
    varBurstRedundancy q b n ≤
      (b : ℝ) * Real.logb 2 q + Real.logb 2 n +
        373 * Real.logb 2 ((1026 * b * bitWidth q : ℕ) : ℝ) := by
  -- Pigeonhole over `UniformSyndromeSpace q b n hq hb`
  let SSpace := UniformSyndromeSpace q b n hq hb
  have hS_pos : 0 < Fintype.card SSpace := by
    have hF := markerRecoveryPrime_spec hb
    have hP' := uniformP'_spec hq hb
    have hsz := (uniform_syndrome_size hq hb hbn).1
    have h1 : 0 < markerRecoveryPrime b hb ^ 309 := pow_pos hF.1.pos 309
    have h2 : 0 < q ^ b := pow_pos (by omega) b
    have h3 : 0 < uniformP' q b hq hb ^ 4 := pow_pos hP'.1.pos 4
    rw [hsz]; positivity
  have hsum : ∑ σ : SSpace,
      (Finset.univ.filter (fun x : Word q n => uniformSyndrome hq hb x = σ)).card = q ^ n := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion (fun σ : SSpace =>
          Finset.univ.filter (fun x : Word q n => uniformSyndrome hq hb x = σ))) = Finset.univ := by
        ext x; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro σ1 _ σ2 _ hne
      exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
  have hex : ∃ σ : SSpace,
      q ^ n ≤ Fintype.card SSpace *
        (Finset.univ.filter (fun x : Word q n => uniformSyndrome hq hb x = σ)).card := by
    by_contra hall; push_neg at hall
    have hlt : ∑ σ : SSpace,
        (Finset.univ.filter (fun x : Word q n => uniformSyndrome hq hb x = σ)).card *
          Fintype.card SSpace < ∑ _σ : SSpace, q ^ n := by
      haveI : Nonempty SSpace := Fintype.card_pos_iff.mp hS_pos
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ => ?_
      have := hall σ; linarith
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨σ, hσ⟩
  let C := Finset.univ.filter (fun x : Word q n => uniformSyndrome hq hb x = σ)
  have hC : IsVarBurstCode b C := by
    intro s hs1 hsb x hx z hz hxz
    rw [Finset.disjoint_left]
    intro y hyx hyz
    have hSx := (Finset.mem_filter.mp hx).2
    have hSz := (Finset.mem_filter.mp hz).2
    exact hxz (uniform_syndrome_deletion_correct hq hb hbn hs1 hsb (hSx.trans hSz.symm) ⟨y, hyx, hyz⟩)
  have hle_B : C.card ≤ maxVarBurstCodeSize q b n := card_le_maxVarBurstCodeSize hC
  have hS_le := (uniform_syndrome_size hq hb hbn).2
  have hmul_nat : q ^ n ≤ n * q ^ b * (1026 * b * bitWidth q) ^ 373 * maxVarBurstCodeSize q b n := by
    calc q ^ n ≤ Fintype.card SSpace * C.card := hσ
      _ ≤ (n * q ^ b * (1026 * b * bitWidth q) ^ 373) * maxVarBurstCodeSize q b n :=
          Nat.mul_le_mul hS_le hle_B
  have hmul_R : (q : ℝ) ^ n ≤
      (n : ℝ) * (q : ℝ) ^ b * ((1026 * b * bitWidth q : ℕ) : ℝ) ^ 373 *
        (maxVarBurstCodeSize q b n : ℝ) := by
    exact_mod_cast hmul_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : (0 : ℝ) < (bitWidth q : ℝ) := by exact_mod_cast bitWidth_pos hq
  have h1026_pos : (0 : ℝ) < ((1026 * b * bitWidth q : ℕ) : ℝ) := by
    have : 0 < 1026 * b * bitWidth q := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (bitWidth_pos hq)
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (maxVarBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxVarBurstCodeSize_pos (by omega : 1 ≤ q)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmul_R
  rw [Real.logb_pow,
    Real.logb_mul (by positivity) hB_pos.ne',
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hn_pos.ne' (by positivity),
    Real.logb_pow, Real.logb_pow] at hlog
  unfold varBurstRedundancy
  rw [Nat.cast_ofNat] at hlog
  linarith

/-- **Corollary 2(2) (Asymptotic Ratio `1 + c` for `b ~ c log₂ n`).**
    If `b : ℕ → ℕ` satisfies `1 ≤ b n ≤ n` eventually and `b n / log₂ n → c` (`c > 0`),
    then both `r_{b(n)}^{exact}(n) / log₂ n → 1 + c` and `r_{≤b(n)}(n) / log₂ n → 1 + c`. -/
theorem uniform_asymptotics_part2 {b : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hb_bounds : ∀ᶠ n in Filter.atTop, 1 ≤ b n ∧ 4 * b n ≤ n)
    (hb_lim : Filter.Tendsto (fun n : ℕ => (b n : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ => exactBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds (1 + c)) ∧
    Filter.Tendsto (fun n : ℕ => varBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds (1 + c)) := by
  have hlog_inf : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    simpa [Real.logb] using Filter.Tendsto.atTop_div_const hpos hlog
  have hinv_zero : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  -- Lower bound sequence: `(b n) / log₂ n + 1 - 2 / log₂ n → 1 + c`
  have hlo_lim : Filter.Tendsto (fun n : ℕ =>
      (b n : ℝ) / Real.logb 2 (n : ℝ) + 1 - 2 / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds (1 + c)) := by
    have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / Real.logb 2 (n : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_inf
    simpa [add_comm] using (hb_lim.add tendsto_const_nhds).sub h2
  -- Upper bound sequence: `(b n) / log₂ n + 1 + 373 * log₂ (1026 * b n) / log₂ n → 1 + c`
  have hlogb_over_logn : Filter.Tendsto (fun n : ℕ =>
      373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 0) := by
    -- `0 ≤ log₂ (1026 * b n) / log₂ n ≤ log₂ (1026 * n) / log₂ n`? No, `b n ~ c log₂ n`,
    -- so `log₂ (1026 * b n) ≤ log₂ (1026 * (c + 1) * log₂ n) = o(log₂ n)`!
    -- Even simpler: for `x > 0`, `log x ≤ √x` (or `log x ≤ x`), wait: `log₂ (1026 * b n) / log₂ n`:
    -- since `b n / log₂ n → c`, eventually `b n ≤ (c + 1) * log₂ n`, so
    -- `log₂ (1026 * b n) ≤ log₂ (1026 * (c + 1)) + log₂ (log₂ n)`, and `log₂ u / u → 0` as `u → ∞`!
    have hlog_div : Filter.Tendsto (fun u : ℝ => Real.logb 2 u / u) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h
      have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : Filter.Tendsto (fun u : ℝ => (Real.log u / u) / Real.log 2) Filter.atTop (nhds 0) := by
        simpa using h.div_const (Real.log 2)
      refine h2.congr fun u => ?_
      simp [Real.logb, div_div, mul_comm]
    have hcomp := hlog_div.comp hlog_inf
    have hbound_b : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ 373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ) ∧
        373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ) ≤
          373 * (Real.logb 2 (1026 * (c + 1)) / Real.logb 2 (n : ℝ) +
            Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) := by
      have hbc : ∀ᶠ n : ℕ in Filter.atTop, (b n : ℝ) / Real.logb 2 (n : ℝ) < c + 1 :=
        hb_lim.eventually (gt_mem_nhds (by linarith))
      have hlog_pos : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) < Real.logb 2 (n : ℝ) :=
        hlog_inf.eventually (Filter.eventually_gt_atTop 1)
      filter_upwards [hb_bounds, hbc, hlog_pos] with n hbn hlt hlp
      have hbn_pos : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hbn.1
      have h1026_pos : (1 : ℝ) ≤ ((1026 * b n : ℕ) : ℝ) := by push_cast; linarith
      constructor
      · have : 0 ≤ Real.logb 2 ((1026 * b n : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) h1026_pos
        positivity
      · have hble : ((1026 * b n : ℕ) : ℝ) ≤ (1026 * (c + 1)) * Real.logb 2 (n : ℝ) := by
          push_cast
          have h1 : (b n : ℝ) < (c + 1) * Real.logb 2 (n : ℝ) := (div_lt_iff₀ (by linarith)).mp hlt
          nlinarith
        have hlog_le : Real.logb 2 ((1026 * b n : ℕ) : ℝ) ≤
            Real.logb 2 (1026 * (c + 1)) + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          calc Real.logb 2 ((1026 * b n : ℕ) : ℝ)
              ≤ Real.logb 2 ((1026 * (c + 1)) * Real.logb 2 (n : ℝ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by linarith) hble
            _ = Real.logb 2 (1026 * (c + 1)) + Real.logb 2 (Real.logb 2 (n : ℝ)) :=
                Real.logb_mul (by positivity) (by linarith)
        have hdiv_le : Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ) ≤
            Real.logb 2 (1026 * (c + 1)) / Real.logb 2 (n : ℝ) +
              Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hlog_le (by linarith)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    have hhi_zero : Filter.Tendsto (fun n : ℕ =>
        373 * (Real.logb 2 (1026 * (c + 1)) / Real.logb 2 (n : ℝ) +
          Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => Real.logb 2 (1026 * (c + 1)) / Real.logb 2 (n : ℝ))
          Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_inf
      simpa using (h1.add hcomp).const_mul (373 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_zero
      (hbound_b.mono fun _ h => h.1) (hbound_b.mono fun _ h => h.2)
  have hhi_lim : Filter.Tendsto (fun n : ℕ =>
      (b n : ℝ) / Real.logb 2 (n : ℝ) + 1 +
        373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds (1 + c)) := by
    simpa [add_comm] using (hb_lim.add tendsto_const_nhds).add hlogb_over_logn
  have hsand : ∀ᶠ n : ℕ in Filter.atTop,
      ((b n : ℝ) / Real.logb 2 (n : ℝ) + 1 - 2 / Real.logb 2 (n : ℝ) ≤
        exactBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ)) ∧
      (exactBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ) ≤
        varBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ)) ∧
      (varBurstRedundancy 2 (b n) n / Real.logb 2 (n : ℝ) ≤
        (b n : ℝ) / Real.logb 2 (n : ℝ) + 1 +
          373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ)) := by
    have hlog_pos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < Real.logb 2 (n : ℝ) :=
      hlog_inf.eventually (Filter.eventually_gt_atTop 0)
    filter_upwards [hb_bounds, hlog_pos] with n hbn hlp
    have hlo := exactBurst_redundancy_lower_ge_4b (q := 2) (by omega) hbn.1 hbn.2
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hlo
    have hup := uniform_asymptotics_part1 (q := 2) (b := b n) (n := n) (by omega) hbn.1 (by omega)
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hup
    have hd2 : bitWidth 2 = 1 := by unfold bitWidth; decide
    rw [hd2, mul_one] at hup
    have hmid : exactBurstRedundancy 2 (b n) n ≤ varBurstRedundancy 2 (b n) n := by
      by_cases hb2 : 2 ≤ b n
      · exact le_trans (exactBurstRedundancy_le_twoLength (by omega))
          (twoLengthBurstRedundancy_le_var (by omega) hb2)
      · have hb1 : b n = 1 := by omega
        rw [hb1]
        unfold exactBurstRedundancy varBurstRedundancy
        have hle : maxVarBurstCodeSize 2 1 n ≤ maxExactBurstCodeSize 2 1 n := by
          obtain ⟨C, hC, hcard⟩ := exists_maxVarBurstCode 2 1 n
          rw [← hcard]; exact card_le_maxExactBurstCodeSize (hC 1 le_rfl le_rfl)
        have hpos : (0 : ℝ) < (maxVarBurstCodeSize 2 1 n : ℝ) := by
          exact_mod_cast maxVarBurstCodeSize_pos (by omega : 1 ≤ 2)
        have hleR : (maxVarBurstCodeSize 2 1 n : ℝ) ≤ (maxExactBurstCodeSize 2 1 n : ℝ) := by
          exact_mod_cast hle
        linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hleR]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := div_le_div_of_nonneg_right (le_of_lt hlo) hlp.le
      have heq : ((b n : ℝ) + Real.logb 2 (n : ℝ) - 2) / Real.logb 2 (n : ℝ) =
          (b n : ℝ) / Real.logb 2 (n : ℝ) + 1 - 2 / Real.logb 2 (n : ℝ) := by
        field_simp [hlp.ne']
      linarith
    · exact div_le_div_of_nonneg_right hmid hlp.le
    · have h1 := div_le_div_of_nonneg_right hup hlp.le
      have heq : ((b n : ℝ) + Real.logb 2 (n : ℝ) + 373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ)) /
          Real.logb 2 (n : ℝ) =
          (b n : ℝ) / Real.logb 2 (n : ℝ) + 1 +
            373 * Real.logb 2 ((1026 * b n : ℕ) : ℝ) / Real.logb 2 (n : ℝ) := by
        field_simp [hlp.ne']
      linarith
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => le_trans h.2.1 h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hsand.mono fun _ h => le_trans h.1 h.2.1) (hsand.mono fun _ h => h.2.2)⟩

/-- **Corollary 2(3) (Sharp `Θ(log₂ b)` Separation at `n = 2b`).**
    For every `b ≥ 2`:
    `log₂ b - log₂ 6 < r_{{b-1,b}}(2b) - r_b^{exact}(2b) ≤ r_{≤b}(2b) - r_b^{exact}(2b) ≤ 374 log₂ b + 1 + 373 log₂ 1026`. -/
theorem uniform_asymptotics_part3 {b : ℕ} (hb : 2 ≤ b) :
    Real.logb 2 (b : ℝ) - Real.logb 2 6 <
      twoLengthBurstRedundancy 2 b (2 * b) - exactBurstRedundancy 2 b (2 * b) ∧
    twoLengthBurstRedundancy 2 b (2 * b) - exactBurstRedundancy 2 b (2 * b) ≤
      varBurstRedundancy 2 b (2 * b) - exactBurstRedundancy 2 b (2 * b) ∧
    varBurstRedundancy 2 b (2 * b) - exactBurstRedundancy 2 b (2 * b) ≤
      374 * Real.logb 2 (b : ℝ) + 1 + 373 * Real.logb 2 1026 := by
  have hsep := exact_vs_variable_separation_below hb (n := 2 * b) (by omega) le_rfl
  have hsub : 2 * b - b = b := by omega
  rw [hsub] at hsep
  refine ⟨hsep.1, hsep.2, ?_⟩
  have hexact := exactBurst_short_regime_redundancy (q := 2) (b := b) (n := 2 * b)
    (by omega) (by omega) le_rfl
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hexact
  have hup := uniform_asymptotics_part1 (q := 2) (b := b) (n := 2 * b)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hup
  have hd2 : bitWidth 2 = 1 := by unfold bitWidth; decide
  rw [hd2, mul_one] at hup
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h2b : Real.logb 2 ((2 * b : ℕ) : ℝ) = 1 + Real.logb 2 (b : ℝ) := by
    push_cast
    rw [Real.logb_mul (by norm_num) hb_pos.ne', Real.logb_self_eq_one (by norm_num)]
  have h1026b : Real.logb 2 ((1026 * b : ℕ) : ℝ) = Real.logb 2 1026 + Real.logb 2 (b : ℝ) := by
    push_cast
    rw [Real.logb_mul (by norm_num) hb_pos.ne']
  rw [h2b, h1026b] at hup
  linarith

end Corollary2

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
