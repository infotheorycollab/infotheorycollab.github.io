import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsConverse

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Good-Block Partition, World 0 / World 1 Coupling (Lemma 5), and No Short-Window FEC (Lemma 6) -/

/-- Conditioning on a deterministic function `f B` of `B` cannot decrease conditional entropy:
`H(A | B) ≤ H(A | f B)`. -/
theorem condEntropy_map_snd_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy P ≤ condEntropy (P.map fun p => (p.1, f p.2)) := by
  have hdrop := condEntropy_conditioning_le (P.map fun p => (p.1, (p.2, f p.2)))
  simp_rw [probDist_map_map] at hdrop
  dsimp only [Function.comp_def] at hdrop
  have h1 : shannonEntropy (P.map fun p => (p.1, (p.2, f p.2))) = shannonEntropy P := by
    have hdet := condEntropy_det_zero P (fun p => f p.2)
    have hsw : shannonEntropy (P.map fun p => (p.1, (p.2, f p.2))) =
        shannonEntropy (P.map fun p => (f p.2, p)) := by
      let eqv : (α × (β × γ)) ≃ (γ × (α × β)) :=
        { toFun := fun q => (q.2.2, (q.1, q.2.1))
          invFun := fun q => (q.2.1, (q.2.2, q.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := Bridge.shannonEntropy_map_equiv eqv (P.map fun p => (p.1, (p.2, f p.2)))
      rw [probDist_map_map] at h; exact h.symm
    rw [hsw]; unfold condEntropy at hdet; rw [probDist_map_snd] at hdet
    have hid : P.map (fun b => b) = P := probDist_map_id P
    rw [hid] at hdet; linarith
  have h2 : shannonEntropy ((P.map fun p => (p.1, (p.2, f p.2))).snd) = shannonEntropy P.snd := by
    have hdet := condEntropy_det_zero P.snd f
    have hsw : shannonEntropy (P.snd.map fun b => (b, f b)) = shannonEntropy (P.snd.map fun b => (f b, b)) := by
      have h := Bridge.shannonEntropy_map_equiv (Equiv.prodComm β γ) (P.snd.map fun b => (b, f b))
      rw [probDist_map_map] at h; exact h.symm
    have hsnd' : (P.map fun p => (p.1, (p.2, f p.2))).snd = P.snd.map fun b => (b, f b) := by
      apply probDist_eq_of_pmf'; intro ⟨b, c⟩
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      trans (∑ p : α × β, if p.2 = b ∧ f p.2 = c then P.pmf p else 0)
      · apply Finset.sum_congr rfl; intro p _
        by_cases h : p.2 = b ∧ f p.2 = c
        · rw [Finset.sum_eq_single p.1]
          · simp [h]
          · intro a _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro a _; simp [h]
      · rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro b' _
        by_cases hb : b' = b ∧ f b' = c
        · simp [hb]
        · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
          by_cases h1 : b' = b
          · subst h1; simp [show f b' ≠ c from fun h2 => hb ⟨rfl, h2⟩]
          · simp [h1]
    rw [hsnd', hsw]; unfold condEntropy at hdet; rw [probDist_map_snd] at hdet
    have hid : P.snd.map (fun b => b) = P.snd := probDist_map_id P.snd
    rw [hid] at hdet; linarith
  have heq : condEntropy (P.map fun p => (p.1, (p.2, f p.2))) = condEntropy P := by
    unfold condEntropy; linarith
  linarith

/-- Starting slot index of block `r` with half-block shift `off` and half-block length `L`. -/
def blockStart (off L r : ℕ) : ℕ := off + 2 * L * r

/-- Arithmetic helper: for `r : Fin K` and `j < 2 * L`, `blockStart off L r.val + j < N`. -/
theorem block_slot_lt {N off L K : ℕ} (hK : off + 2 * L * K ≤ N) (r : Fin K) {j : ℕ}
    (hj : j < 2 * L) : blockStart off L r.val + j < N := by
  unfold blockStart
  have h1 : 2 * L * (r.val + 1) ≤ 2 * L * K := Nat.mul_le_mul_left (2 * L) r.isLt
  have h2 : 2 * L * (r.val + 1) = 2 * L * r.val + 2 * L := by ring
  omega

/-- Arithmetic helper: `blockStart off L r.val ≤ N` for `r : Fin K`. -/
theorem blockStart_le {N off L K : ℕ} (hK : off + 2 * L * K ≤ N) (r : Fin K) :
    blockStart off L r.val ≤ N := by
  unfold blockStart
  have h1 : 2 * L * r.val ≤ 2 * L * K := Nat.mul_le_mul_left (2 * L) (Nat.le_of_lt r.isLt)
  omega

/-- Slot `t` belongs to block `B_r = [blockStart, blockStart + 2L)`. -/
def inBlock {N : ℕ} (off L r : ℕ) (t : Fin N) : Prop :=
  blockStart off L r ≤ t.val ∧ t.val < blockStart off L r + 2 * L

/-- Slot `t` belongs to the first half `B_r^{first} = [blockStart, blockStart + L)`. -/
def inFirstHalf {N : ℕ} (off L r : ℕ) (t : Fin N) : Prop :=
  blockStart off L r ≤ t.val ∧ t.val < blockStart off L r + L

/-- Slot `t` belongs to the second half `B_r^{second} = [blockStart + L, blockStart + 2L)`. -/
def inSecondHalf {N : ℕ} (off L r : ℕ) (t : Fin N) : Prop :=
  blockStart off L r + L ≤ t.val ∧ t.val < blockStart off L r + 2 * L

/-- A block `r < K` is good (strictly alternating) if no two adjacent slots inside `B_r`
have the same speaker. -/
def isGoodBlock {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hK : off + 2 * L * K ≤ N) (r : Fin K) : Prop :=
  ∀ j : Fin (2 * L - 1),
    s ⟨blockStart off L r.val + j.val, block_slot_lt hK r (by omega)⟩ ≠
    s ⟨blockStart off L r.val + j.val + 1, by
      rw [Nat.add_assoc]; exact block_slot_lt hK r (by omega)⟩

/-- Finset of good (strictly alternating) blocks `R_good ⊆ Fin K`. -/
noncomputable def goodBlocks {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hK : off + 2 * L * K ≤ N) : Finset (Fin K) :=
  Finset.univ.filter (isGoodBlock s off L K hK)

/-- Alice's slots in the first half `B_r^{first}` of block `r`. -/
noncomputable def firstHalfAlice {N : ℕ} (s : Fin N → Bool) (off L r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun t : Fin N => inFirstHalf off L r t ∧ s t = false

/-- Bob's slots in the second half `B_r^{second}` of block `r`. -/
noncomputable def secondHalfBob {N : ℕ} (s : Fin N → Bool) (off L r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun t : Fin N => inSecondHalf off L r t ∧ s t = true

/-- Number of good blocks satisfies `|R_good| ≥ K - d(s)`. -/
theorem goodBlocks_card_ge {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hL : 1 ≤ L) (hK : off + 2 * L * K ≤ N) :
    (K : ℝ) - (sameSpeakerAdj s : ℝ) ≤ ((goodBlocks s off L K hK).card : ℝ) := by
  by_cases hK0 : K = 0
  · subst hK0; simp only [Nat.cast_zero, zero_sub]
    linarith [Nat.cast_nonneg (α := ℝ) (sameSpeakerAdj s), Nat.cast_nonneg (α := ℝ) (goodBlocks s off L 0 hK).card]
  have hNpos : 2 ≤ N := by
    have : 2 * L * 1 ≤ 2 * L * K := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hK0)
    omega
  have hbad_le : (Finset.univ \ goodBlocks s off L K hK).card ≤ sameSpeakerAdj s := by
    have hex : ∀ r ∈ Finset.univ \ goodBlocks s off L K hK,
        ∃ j : Fin (2 * L - 1),
          s ⟨blockStart off L r.val + j.val, block_slot_lt hK r (by omega)⟩ =
          s ⟨blockStart off L r.val + j.val + 1, by
            rw [Nat.add_assoc]; exact block_slot_lt hK r (by omega)⟩ := by
      intro r hr
      have hnot : ¬ isGoodBlock s off L K hK r := by
        intro hg; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      unfold isGoodBlock at hnot
      push Not at hnot
      exact hnot
    choose jOf hjOf using hex
    unfold sameSpeakerAdj
    apply Finset.card_le_card_of_injOn
      (fun r => if hr : r ∈ Finset.univ \ goodBlocks s off L K hK then
        (⟨blockStart off L r.val + (jOf r hr).val, by
          have hlt := block_slot_lt hK r (j := (jOf r hr).val + 1) (by omega)
          omega⟩ : Fin (N - 1))
        else ⟨0, by omega⟩)
    · intro r hr
      rw [Finset.mem_coe] at hr
      simp only [hr, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjOf r hr
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe] at hr1 hr2
      simp only [hr1, hr2, ↓reduceDIte] at heq
      have hval : blockStart off L r1.val + (jOf r1 hr1).val = blockStart off L r2.val + (jOf r2 hr2).val :=
        Fin.mk.inj heq
      unfold blockStart at hval
      have h1 := (jOf r1 hr1).isLt
      have h2 := (jOf r2 hr2).isLt
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 * L * (r1.val + 1) ≤ 2 * L * r2.val := Nat.mul_le_mul_left _ hlt
        have hexp : 2 * L * (r1.val + 1) = 2 * L * r1.val + 2 * L := by ring
        omega
      · have hmul : 2 * L * (r2.val + 1) ≤ 2 * L * r1.val := Nat.mul_le_mul_left _ hgt
        have hexp : 2 * L * (r2.val + 1) = 2 * L * r2.val + 2 * L := by ring
        omega
  have hcard_sdiff : (Finset.univ \ goodBlocks s off L K hK).card = K - (goodBlocks s off L K hK).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle_nat : K ≤ (goodBlocks s off L K hK).card + sameSpeakerAdj s := by omega
  have hle_R : (K : ℝ) ≤ ((goodBlocks s off L K hK).card : ℝ) + (sameSpeakerAdj s : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/-- In a good block with even `L`, every adjacent pair `(2i, 2i+1)` contains one Alice slot and one Bob slot,
so `firstHalfAlice` has cardinality `L / 2`. -/
theorem firstHalfAlice_card {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    {r : Fin K} (hr : r ∈ goodBlocks s off L K hK) :
    (firstHalfAlice s off L r.val).card = L / 2 := by
  have hgood := (Finset.mem_filter.mp hr).2
  obtain ⟨m, rfl⟩ := hLeven
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hpair : ∀ i : Fin m,
      s ⟨blockStart off (m + m) r.val + 2 * i.val, block_slot_lt hK r (by have := i.isLt; omega)⟩ ≠
      s ⟨blockStart off (m + m) r.val + 2 * i.val + 1, by
        rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩ := by
    intro i
    exact hgood ⟨2 * i.val, by have := i.isLt; omega⟩
  let pick : Fin m → Fin N := fun i =>
    if s ⟨blockStart off (m + m) r.val + 2 * i.val, block_slot_lt hK r (by have := i.isLt; omega)⟩ = false
    then ⟨blockStart off (m + m) r.val + 2 * i.val, block_slot_lt hK r (by have := i.isLt; omega)⟩
    else ⟨blockStart off (m + m) r.val + 2 * i.val + 1, by
      rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
  trans (Finset.univ : Finset (Fin m)).card
  swap; · simp
  symm
  apply Finset.card_bij (fun i _ => pick i)
  · intro i _
    rw [firstHalfAlice, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pick, inFirstHalf]
    split_ifs with h
    · exact ⟨⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; have := i.isLt; omega⟩, h⟩
    · refine ⟨⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; have := i.isLt; omega⟩, ?_⟩
      have hne := hpair i
      cases h1 : s ⟨blockStart off (m + m) r.val + 2 * i.val, block_slot_lt hK r (by have := i.isLt; omega)⟩
      · exact absurd h1 h
      · cases h2 : s ⟨blockStart off (m + m) r.val + 2 * i.val + 1, by
            rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
        · rfl
        · rw [h1, h2] at hne; exact absurd rfl hne
  · intro i1 _ i2 _ heq
    have hval : (pick i1).val = (pick i2).val := congrArg Fin.val heq
    dsimp only [pick] at hval
    split_ifs at hval <;> (apply Fin.ext; dsimp only at hval; omega)
  · intro t ht
    rw [firstHalfAlice, Finset.mem_filter] at ht
    obtain ⟨_, ⟨⟨hge, hlt⟩, hst⟩⟩ := ht
    let idx : Fin m := ⟨(t.val - blockStart off (m + m) r.val) / 2, by omega⟩
    refine ⟨idx, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [pick]
    have hrem : (t.val - blockStart off (m + m) r.val) % 2 = 0 ∨
                (t.val - blockStart off (m + m) r.val) % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · have ht0 : blockStart off (m + m) r.val + 2 * idx.val = t.val := by dsimp [idx]; omega
      have hsf : s ⟨blockStart off (m + m) r.val + 2 * idx.val, block_slot_lt hK r (by have := idx.isLt; omega)⟩ = false := by
        convert hst using 2; exact Fin.ext ht0
      rw [ite_eq_left hsf]; exact ht0
    · have ht1 : blockStart off (m + m) r.val + 2 * idx.val + 1 = t.val := by dsimp [idx]; omega
      have hsf1 : s ⟨blockStart off (m + m) r.val + 2 * idx.val + 1, by
          rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := idx.isLt; omega)⟩ = false := by
        convert hst using 2; exact Fin.ext ht1
      have hne := hpair idx
      have hst0 : s ⟨blockStart off (m + m) r.val + 2 * idx.val, block_slot_lt hK r (by have := idx.isLt; omega)⟩ ≠ false := by
        intro h0; exact hne (h0.trans hsf1.symm)
      rw [ite_eq_right hst0]; exact ht1

/-- Symmetrically, `secondHalfBob` has cardinality `L / 2` in every good block with even `L`. -/
theorem secondHalfBob_card {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    {r : Fin K} (hr : r ∈ goodBlocks s off L K hK) :
    (secondHalfBob s off L r.val).card = L / 2 := by
  have hgood := (Finset.mem_filter.mp hr).2
  obtain ⟨m, rfl⟩ := hLeven
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hpair : ∀ i : Fin m,
      s ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val, by
        rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩ ≠
      s ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1, by
        have : blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1 =
               blockStart off (m + m) r.val + ((m + m) + 2 * i.val + 1) := by omega
        rw [this]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩ := by
    intro i
    have hg := hgood ⟨(m + m) + 2 * i.val, by have := i.isLt; omega⟩
    convert hg using 2 <;> apply Fin.ext <;> dsimp only <;> omega
  let pick : Fin m → Fin N := fun i =>
    if s ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val, by
        rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩ = true
    then ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val, by
        rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
    else ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1, by
        have : blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1 =
               blockStart off (m + m) r.val + ((m + m) + 2 * i.val + 1) := by omega
        rw [this]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
  trans (Finset.univ : Finset (Fin m)).card
  swap; · simp
  symm
  apply Finset.card_bij (fun i _ => pick i)
  · intro i _
    rw [secondHalfBob, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pick, inSecondHalf]
    split_ifs with h
    · exact ⟨⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; have := i.isLt; omega⟩, h⟩
    · refine ⟨⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; have := i.isLt; omega⟩, ?_⟩
      have hne := hpair i
      cases h1 : s ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val, by
          rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
      · cases h2 : s ⟨blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1, by
            have : blockStart off (m + m) r.val + (m + m) + 2 * i.val + 1 =
                   blockStart off (m + m) r.val + ((m + m) + 2 * i.val + 1) := by omega
            rw [this]; exact block_slot_lt hK r (by have := i.isLt; omega)⟩
        · rw [h1, h2] at hne; exact absurd rfl hne
        · rfl
      · exact absurd h1 h
  · intro i1 _ i2 _ heq
    have hval : (pick i1).val = (pick i2).val := congrArg Fin.val heq
    dsimp only [pick] at hval
    split_ifs at hval <;> (apply Fin.ext; dsimp only at hval; omega)
  · intro t ht
    rw [secondHalfBob, Finset.mem_filter] at ht
    obtain ⟨_, ⟨⟨hge, hlt⟩, hst⟩⟩ := ht
    let idx : Fin m := ⟨(t.val - (blockStart off (m + m) r.val + (m + m))) / 2, by omega⟩
    refine ⟨idx, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [pick]
    have hrem : (t.val - (blockStart off (m + m) r.val + (m + m))) % 2 = 0 ∨
                (t.val - (blockStart off (m + m) r.val + (m + m))) % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · have ht0 : blockStart off (m + m) r.val + (m + m) + 2 * idx.val = t.val := by dsimp [idx]; omega
      have hsf : s ⟨blockStart off (m + m) r.val + (m + m) + 2 * idx.val, by
          rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := idx.isLt; omega)⟩ = true := by
        convert hst using 2; exact Fin.ext ht0
      rw [ite_eq_left hsf]; exact ht0
    · have ht1 : blockStart off (m + m) r.val + (m + m) + 2 * idx.val + 1 = t.val := by dsimp [idx]; omega
      have hsf1 : s ⟨blockStart off (m + m) r.val + (m + m) + 2 * idx.val + 1, by
          have : blockStart off (m + m) r.val + (m + m) + 2 * idx.val + 1 =
                 blockStart off (m + m) r.val + ((m + m) + 2 * idx.val + 1) := by omega
          rw [this]; exact block_slot_lt hK r (by have := idx.isLt; omega)⟩ = true := by
        convert hst using 2; exact Fin.ext ht1
      have hne := hpair idx
      have hst0 : s ⟨blockStart off (m + m) r.val + (m + m) + 2 * idx.val, by
          rw [Nat.add_assoc]; exact block_slot_lt hK r (by have := idx.isLt; omega)⟩ ≠ true := by
        intro h0; exact hne (h0.trans hsf1.symm)
      rw [ite_eq_right hst0]; exact ht1

/-! #### World 0 and World 1 Coupled Masks and Deterministic No-Feedback Agreement -/

/-- World-0 mask: zero all erasures inside `B_r`, keeping `e` unchanged outside `B_r`. -/
noncomputable def maskW0 {N : ℕ} (off L r : ℕ) (e : Fin N → Bool) : Fin N → Bool :=
  fun t => if inBlock off L r t then false else e t

/-- World-1 mask: erase ONLY `tStar` inside `B_r`, keeping `e` unchanged outside `B_r`. -/
noncomputable def maskW1 {N : ℕ} (off L r : ℕ) (e : Fin N → Bool) (tStar : Fin N) : Fin N → Bool :=
  fun t => if t = tStar then true else if inBlock off L r t then false else e t

/-- Alice's received symbols inside block `B_r`. -/
def heardAliceBlock {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) (r : Fin K)
    (xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool)) : Fin (2 * L) → Option Bool :=
  fun j => heardAlice strat xye ⟨blockStart off L r.val + j.val, block_slot_lt hK r j.isLt⟩

/-- Causality of `OrderedStrategy.run`: if two erasure masks agree on all slots `< k`,
then the runs of length `k` are identical. -/
theorem run_eq_of_mask_eq_lt {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (x : TreeInput T 0) (y : TreeInput T 1) (e1 e2 : Fin N → Bool)
    (k : ℕ) (hk : k ≤ N) (hmask : ∀ t : Fin N, t.val < k → e1 t = e2 t) :
    strat.run x y e1 k hk = strat.run x y e2 k hk := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    funext i
    have hprev := ih (Nat.le_of_succ_le hk) (fun t ht => hmask t (Nat.lt_succ_of_lt ht))
    by_cases him : i.val < m
    · let i' : Fin m := ⟨i.val, him⟩
      have h1 := strat.run_castLE x y e1 (Nat.le_succ m) hk i'
      have h2 := strat.run_castLE x y e2 (Nat.le_succ m) hk i'
      have hcast : Fin.castLE (Nat.le_succ m) i' = i := Fin.ext rfl
      rw [hcast] at h1 h2
      rw [h1, h2]
      exact congrFun hprev i'
    · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst hlast
      rw [strat.run_last x y e1 ⟨m, hk⟩, strat.run_last x y e2 ⟨m, hk⟩]
      rw [hmask ⟨m, hk⟩ (Nat.lt_succ_self m), hprev]

/-- **Lemma 5 (Deterministic no-feedback agreement on `D_r`):**
For any good block `r` and Alice slot `tStar ∈ B_r^{first}`:
1. Everywhere (even off `D_r`), the runs strictly before `tStar` coincide, so
   `U_{t^*}^{(1)} = U_{t^*}^{(0)}`.
2. On the event `D_r := {heardAliceBlock (xy, maskW1 e tStar) = heardAliceBlock (xy, maskW0 e)}`,
   Alice's transmissions agree at EVERY Alice slot `t ∈ B_r`, and Bob's received view `heardBob`
   agrees at EVERY slot `t < blockStart + 2L` with `t ≠ tStar` (both `< tStar` and `(tStar, b_r]`). -/
theorem coupling_no_feedback_agreement {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) (r : Fin K)
    (xy : TreeInput T 0 × TreeInput T 1) (e : Fin N → Bool)
    (tStar : Fin N) (htStar : tStar ∈ firstHalfAlice strat.schedule off L r.val) :
    let e0 := maskW0 off L r.val e
    let e1 := maskW1 off L r.val e tStar
    (∀ t : Fin N, t.val < tStar.val →
      strat.run xy.1 xy.2 e1 N le_rfl t = strat.run xy.1 xy.2 e0 N le_rfl t) ∧
    (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e1 tStar.val tStar.isLt.le) =
     strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e0 tStar.val tStar.isLt.le)) ∧
    (heardAliceBlock strat off L K hK r (xy, e1) = heardAliceBlock strat off L K hK r (xy, e0) →
      (∀ t : Fin N, inBlock off L r.val t → strat.schedule t = false →
        strat.send xy.1 xy.2 t (strat.run xy.1 xy.2 e1 t.val t.isLt.le) =
        strat.send xy.1 xy.2 t (strat.run xy.1 xy.2 e0 t.val t.isLt.le)) ∧
      (∀ t : Fin N, t.val < blockStart off L r.val + 2 * L → t ≠ tStar →
        heardBob strat (xy, e1) t = heardBob strat (xy, e0) t)) := by
  intro e0 e1
  have hrun_lt : strat.run xy.1 xy.2 e1 tStar.val tStar.isLt.le =
      strat.run xy.1 xy.2 e0 tStar.val tStar.isLt.le := by
    apply run_eq_of_mask_eq_lt
    intro t ht
    have hne : t ≠ tStar := fun h => by subst h; exact lt_irrefl _ ht
    simp [e0, e1, maskW0, maskW1, hne]
  have hpart1 : ∀ t : Fin N, t.val < tStar.val →
      strat.run xy.1 xy.2 e1 N le_rfl t = strat.run xy.1 xy.2 e0 N le_rfl t := by
    intro t ht
    let t' : Fin tStar.val := ⟨t.val, ht⟩
    have h1 := strat.run_castLE xy.1 xy.2 e1 tStar.isLt.le le_rfl t'
    have h2 := strat.run_castLE xy.1 xy.2 e0 tStar.isLt.le le_rfl t'
    have hcast' : Fin.castLE tStar.isLt.le t' = t := Fin.ext rfl
    rw [hcast'] at h1 h2
    rw [h1, h2]
    exact congrFun hrun_lt t'
  refine ⟨hpart1, by rw [hrun_lt], ?_⟩
  intro hDr
  have hheardA_all : ∀ t : Fin N, t.val < blockStart off L r.val + 2 * L →
      heardAlice strat (xy, e1) t = heardAlice strat (xy, e0) t := by
    intro t ht
    by_cases hge : blockStart off L r.val ≤ t.val
    · let j : Fin (2 * L) := ⟨t.val - blockStart off L r.val, by omega⟩
      have hj := congrFun hDr j
      have hteq : (⟨blockStart off L r.val + j.val, block_slot_lt hK r j.isLt⟩ : Fin N) = t :=
        Fin.ext (by dsimp [j]; omega)
      simpa [heardAliceBlock, hteq] using hj
    · have htStar_ge : blockStart off L r.val ≤ tStar.val :=
        (Finset.mem_filter.mp htStar).2.1.1
      have ht_lt : t.val < tStar.val := by omega
      simp only [heardAlice, heard, Fin.castLE_refl]
      rw [hpart1 t ht_lt]
  have halice_send : ∀ t : Fin N, inBlock off L r.val t → strat.schedule t = false →
      strat.send xy.1 xy.2 t (strat.run xy.1 xy.2 e1 t.val t.isLt.le) =
      strat.send xy.1 xy.2 t (strat.run xy.1 xy.2 e0 t.val t.isLt.le) := by
    intro t ht hs
    unfold OrderedStrategy.send
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext i
    have hi_lt : i.val < blockStart off L r.val + 2 * L := lt_trans i.isLt ht.2
    let ti : Fin N := ⟨i.val, lt_trans i.isLt t.isLt⟩
    have hA := hheardA_all ti hi_lt
    simp only [heardAlice, heard, Fin.castLE_refl] at hA
    have h1 := strat.run_castLE xy.1 xy.2 e1 t.isLt.le le_rfl i
    have h2 := strat.run_castLE xy.1 xy.2 e0 t.isLt.le le_rfl i
    have hcast : Fin.castLE t.isLt.le i = ti := Fin.ext rfl
    rw [hcast] at h1 h2
    simp only [heard, hcast]
    rw [← h1, ← h2]
    exact hA
  refine ⟨halice_send, ?_⟩
  intro t ht hne
  by_cases hge : blockStart off L r.val ≤ t.val
  · have hin : inBlock off L r.val t := ⟨hge, ht⟩
    simp only [heardBob, heard, Fin.castLE_refl]
    by_cases hs : strat.schedule t = true
    · simp [hs]
    · have hsf : strat.schedule t = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have h1 := strat.run_castLE xy.1 xy.2 e1 t.isLt le_rfl (Fin.last t.val)
      have h2 := strat.run_castLE xy.1 xy.2 e0 t.isLt le_rfl (Fin.last t.val)
      have hcast : Fin.castLE t.isLt (Fin.last t.val) = t := Fin.ext rfl
      rw [hcast] at h1 h2
      rw [h1, h2, strat.run_last xy.1 xy.2 e1 t, strat.run_last xy.1 xy.2 e0 t]
      have he10 : e1 t = e0 t := by simp [e0, e1, maskW0, maskW1, hne]
      rw [he10, halice_send t hin hsf]
  · have htStar_ge : blockStart off L r.val ≤ tStar.val :=
      (Finset.mem_filter.mp htStar).2.1.1
    have ht_lt : t.val < tStar.val := by omega
    simp only [heardBob, heard, Fin.castLE_refl]
    rw [hpart1 t ht_lt]

/-! #### Lemma 5 Part 2 (`lem:coupling`): Quantitative Disjoint-Block Coupling Bound -/

/-- Auxiliary: Bernoulli inequality `1 - n * ε ≤ (1 - ε)^n` for `ε ∈ [0, 1]`. -/
theorem one_sub_mul_le_pow {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - ε := by linarith
    have h2 : (1 - (m : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ m * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hε hε)]

/-- Upper bound `1 - (1 - ε)^n ≤ n * ε` for `ε ∈ [0, 1]`. -/
theorem one_sub_pow_le_mul {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (n : ℕ) :
    1 - (1 - ε) ^ n ≤ (n : ℝ) * ε := by
  linarith [one_sub_mul_le_pow hε hε' n]

/-- Product of i.i.d. `Bern(ε)` splits independently across `S ⊆ Fin N` and `Sᶜ`. -/
theorem mask_split_prob {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (S : Finset (Fin N)) (f : ({t : Fin N // t ∈ S} → Bool) → ℝ)
    (g : ({t : Fin N // t ∉ S} → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e => f (fun t => e t.1) * g (fun t => e t.1)) =
      (∑ eS : {t : Fin N // t ∈ S} → Bool,
        (∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t)) * f eS) *
      (∑ eC : {t : Fin N // t ∉ S} → Bool,
        (∏ t : {t : Fin N // t ∉ S}, (ProbDist.bernoulli ε hε hε').pmf (eC t)) * g eC) := by
  let P := ProbDist.bernoulli ε hε hε'
  let eqv : (Fin N → Bool) ≃ ({t : Fin N // t ∈ S} → Bool) × ({t : Fin N // t ∉ S} → Bool) :=
    { toFun := fun e => (fun t => e t.1, fun t => e t.1)
      invFun := fun p t => if h : t ∈ S then p.1 ⟨t, h⟩ else p.2 ⟨t, h⟩
      left_inv := fun e => by funext t; by_cases h : t ∈ S <;> simp [h]
      right_inv := fun ⟨eS, eC⟩ => by
        apply Prod.ext
        · funext t; simp [t.2]
        · funext t; simp [t.2] }
  unfold maskExpect
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro eS _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro eC _
  have hpmf : (Bridge.iidDist P N).pmf (eqv.symm (eS, eC)) =
      (∏ t : {t : Fin N // t ∈ S}, P.pmf (eS t)) * (∏ t : {t : Fin N // t ∉ S}, P.pmf (eC t)) := by
    unfold Bridge.iidDist; dsimp only
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t : Fin N => t ∈ S)]
    congr 1
    · have h1 : (∏ t : {t : Fin N // t ∈ S}, P.pmf (eqv.symm (eS, eC) t.1)) =
          ∏ t : {t : Fin N // t ∈ S}, P.pmf (eS t) := by
        apply Fintype.prod_congr; intro t; simp [eqv, t.2]
      convert h1
    · have h2 : (∏ t : {t : Fin N // t ∉ S}, P.pmf (eqv.symm (eS, eC) t.1)) =
          ∏ t : {t : Fin N // t ∉ S}, P.pmf (eC t) := by
        apply Fintype.prod_congr; intro t; simp [eqv, t.2]
      convert h2
  have hf : (fun t : {t : Fin N // t ∈ S} => eqv.symm (eS, eC) t.1) = eS := by
    funext t; simp [eqv, t.2]
  have hg : (fun t : {t : Fin N // t ∉ S} => eqv.symm (eS, eC) t.1) = eC := by
    funext t; simp [eqv, t.2]
  dsimp only
  rw [hpmf, hf, hg]; ring

/-- On a good block `r`, the coupling mismatch probability `ζ_r` averaged over uniform
`tStar ∈ firstHalfAlice`. -/
noncomputable def blockZeta {T N : ℕ} (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) (r : Fin K)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) : ℝ :=
  (1 / ((firstHalfAlice strat.schedule off L r.val).card : ℝ)) *
    ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if heardAliceBlock strat off L K hK r (xye.1, maskW1 off L r.val xye.2 tStar) ≠
           heardAliceBlock strat off L K hK r (xye.1, maskW0 off L r.val xye.2)
        then (1 : ℝ) else 0)

/-- Every discrete distribution has a mode `a*` whose non-mode probability `q = 1 - P(a*)`
satisfies `q ≤ H(P)` and `phiEnt q ≤ H(P)`. -/
private theorem exists_mode_phiEnt_le {α : Type*} [Fintype α] [Nonempty α] (P : ProbDist α) :
    ∃ aStar : α,
      (1 - P.pmf aStar) ≤ shannonEntropy P ∧
      phiEnt (1 - P.pmf aStar) ≤ shannonEntropy P ∧
      ∀ a : α, P.pmf a ≤ P.pmf aStar := by
  obtain ⟨aStar, _, hmax⟩ := Finset.exists_max_image Finset.univ P.pmf Finset.univ_nonempty
  have hbound := elem_entropy_phi_bound P aStar (fun a => hmax a (Finset.mem_univ a))
  exact ⟨aStar, hbound.1, hbound.2, fun a => hmax a (Finset.mem_univ a)⟩

/-- Chain rule sum over disjoint good blocks is bounded by `H(Y_A | X, P, E_B)`. -/
theorem sum_goodBlocks_condEntropy_le {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hK : off + 2 * L * K ≤ N) :
    ∑ r ∈ goodBlocks strat.schedule off L K hK,
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardAliceBlock strat off L K hK r xye,
          ((xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
            erasuresOn (bobSlots strat.schedule) xye.2),
           fun j : Fin (blockStart off L r.val) =>
            heardAlice strat xye ⟨j.val, lt_of_lt_of_le j.isLt (blockStart_le hK r)⟩))) ≤
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye,
          (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
            erasuresOn (bobSlots strat.schedule) xye.2))) := by
  rw [condEntropy_fin_chain_rule]
  have hblk : ∀ r : Fin K,
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardAliceBlock strat off L K hK r xye,
          ((xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
            erasuresOn (bobSlots strat.schedule) xye.2),
           fun j : Fin (blockStart off L r.val) =>
            heardAlice strat xye ⟨j.val, lt_of_lt_of_le j.isLt (blockStart_le hK r)⟩))) =
      ∑ j : Fin (2 * L),
        condEntropy (((jointLaw T N ε hε hε').map fun xye =>
          (heardAlice strat xye,
            (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
              erasuresOn (bobSlots strat.schedule) xye.2))).map fun zb =>
          (zb.1 ⟨blockStart off L r.val + j.val, block_slot_lt hK r j.isLt⟩,
           (zb.2, fun u : Fin (blockStart off L r.val + j.val) =>
             zb.1 ⟨u.val, lt_trans u.isLt (block_slot_lt hK r j.isLt)⟩))) := by
    intro r
    rw [condEntropy_fin_chain_rule]
    apply Finset.sum_congr rfl; intro j _
    simp_rw [probDist_map_map]
    let s := blockStart off L r.val
    let eqv : (((TreeInput T 0 × ((Fin T → Bool) × ({t : Fin N // t ∈ bobSlots strat.schedule} → Bool))) ×
                (Fin s → Option Bool)) × (Fin j.val → Option Bool)) ≃
              ((TreeInput T 0 × ((Fin T → Bool) × ({t : Fin N // t ∈ bobSlots strat.schedule} → Bool))) ×
                (Fin (s + j.val) → Option Bool)) :=
      { toFun := fun p => (p.1.1, fun u => if h : u.val < s then p.1.2 ⟨u.val, h⟩ else p.2 ⟨u.val - s, by omega⟩)
        invFun := fun q => ((q.1, fun u => q.2 ⟨u.val, by omega⟩), fun u => q.2 ⟨s + u.val, by omega⟩)
        left_inv := fun ⟨⟨c, f1⟩, f2⟩ => by
          apply Prod.ext
          · apply Prod.ext; · rfl
            · funext u; simp [u.isLt]
          · funext u; have hlt : ¬ (s + u.val < s) := by omega
            simp [hlt]
        right_inv := fun ⟨c, g⟩ => by
          apply Prod.ext; · rfl
          · funext u
            by_cases h : u.val < s
            · simp [h]
            · simp only [h, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega }
    have h := condEntropy_map_equiv_snd
      ((jointLaw T N ε hε hε').map
        ((fun zb => (zb.1 j, (zb.2, fun u : Fin j.val => zb.1 ⟨u.val, lt_trans u.isLt j.isLt⟩))) ∘
          fun xye => (heardAliceBlock strat off L K hK r xye,
            ((xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
              erasuresOn (bobSlots strat.schedule) xye.2),
             fun u : Fin s => heardAlice strat xye ⟨u.val, lt_of_lt_of_le u.isLt (blockStart_le hK r)⟩))))
      eqv
    rw [probDist_map_map] at h
    rw [← h]
    congr 2; funext xye
    apply Prod.ext
    · rfl
    · dsimp only [Function.comp_def, eqv, Equiv.coe_fn_mk]
      apply Prod.ext; · rfl
      · funext u
        by_cases hu : u.val < s
        · simp [hu]
        · simp only [hu, ↓reduceDIte, heardAliceBlock]
          congr 1; apply Fin.ext; dsimp only; omega
  simp_rw [hblk]
  rw [← Finset.sum_product']
  let embed : Fin K × Fin (2 * L) → Fin N := fun p =>
    ⟨blockStart off L p.1.val + p.2.val, block_slot_lt hK p.1 p.2.isLt⟩
  have hinj : Set.InjOn embed ((goodBlocks strat.schedule off L K hK ×ˢ (Finset.univ : Finset (Fin (2 * L))) : Finset _)) := by
    intro ⟨r1, j1⟩ _ ⟨r2, j2⟩ _ heq
    have hval : blockStart off L r1.val + j1.val = blockStart off L r2.val + j2.val := Fin.mk.inj heq
    unfold blockStart at hval
    have hr : r1 = r2 := by
      apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 * L * (r1.val + 1) ≤ 2 * L * r2.val := Nat.mul_le_mul_left _ hlt
        have hexp : 2 * L * (r1.val + 1) = 2 * L * r1.val + 2 * L := by ring
        have := j1.isLt; omega
      · have hmul : 2 * L * (r2.val + 1) ≤ 2 * L * r1.val := Nat.mul_le_mul_left _ hgt
        have hexp : 2 * L * (r2.val + 1) = 2 * L * r2.val + 2 * L := by ring
        have := j2.isLt; omega
    subst hr
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hval))
  let term : Fin N → ℝ := fun t =>
    condEntropy (((jointLaw T N ε hε hε').map fun xye =>
      (heardAlice strat xye,
        (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
          erasuresOn (bobSlots strat.schedule) xye.2))).map fun zb =>
      (zb.1 t, (zb.2, fun u : Fin t.val => zb.1 ⟨u.val, lt_trans u.isLt t.isLt⟩)))
  have hsum_img : ∑ p ∈ goodBlocks strat.schedule off L K hK ×ˢ (Finset.univ : Finset (Fin (2 * L))),
      term (embed p) =
      ∑ t ∈ (goodBlocks strat.schedule off L K hK ×ˢ (Finset.univ : Finset (Fin (2 * L)))).image embed,
        term t :=
    (Finset.sum_image (f := term) (fun p1 hp1 p2 hp2 h => hinj (Finset.mem_coe.mpr hp1) (Finset.mem_coe.mpr hp2) h)).symm
  change ∑ p ∈ goodBlocks strat.schedule off L K hK ×ˢ (Finset.univ : Finset (Fin (2 * L))),
      term (embed p) ≤ ∑ t : Fin N, term t
  rw [hsum_img]
  exact Finset.sum_le_univ_sum_of_nonneg fun t => Bridge.condEntropy_nonneg _

/-- Generic marginal pmf identity: `(P.map (fun x => (Z x, C x))).snd.pmf c = P(C = c)`. -/
private theorem map_snd_pmf_eq_distExpect {ω α β : Type*} [Fintype ω] [Fintype α] [Fintype β]
    (P : ProbDist ω) (Z : ω → α) (C : ω → β) (c : β) :
    (P.map fun x => (Z x, C x)).snd.pmf c = distExpect P (fun x => if C x = c then (1 : ℝ) else 0) := by
  rw [probDist_map_snd]; simp only [ProbDist.map, distExpect]
  apply Finset.sum_congr rfl; intro x _; by_cases h : C x = c <;> simp [h]

/-- Generic mode-deviation bounds given `F ⊥ C` with `P(F = true) = pL ≤ 1/e`:
1. `P(Z ≠ zStar(C) ∧ F = true) ≤ H(Z | C) / log_2(1 / pL)`,
2. `P(Z ≠ zStar(C) ∧ F = false) ≤ H(Z | C)`. -/
private theorem mode_F1_F0_bounds {ω α β : Type*} [Fintype ω] [Fintype α] [Nonempty α] [Fintype β]
    (P : ProbDist ω) (Z : ω → α) (C : ω → β) (F : ω → Bool)
    {pL : ℝ} (hpL_pos : 0 < pL) (hpL_le : pL ≤ 1 / Real.exp 1)
    (hIndep : ∀ c : β,
      distExpect P (fun x => if C x = c ∧ F x = true then (1 : ℝ) else 0) =
        pL * (P.map fun x => (Z x, C x)).snd.pmf c ∧
      distExpect P (fun x => if C x = c ∧ F x = false then (1 : ℝ) else 0) =
        (1 - pL) * (P.map fun x => (Z x, C x)).snd.pmf c)
    (zStar : β → α)
    (hz1 : ∀ c, 1 - (condDist (P.map fun x => (Z x, C x)) c).pmf (zStar c) ≤
      shannonEntropy (condDist (P.map fun x => (Z x, C x)) c))
    (hz2 : ∀ c, phiEnt (1 - (condDist (P.map fun x => (Z x, C x)) c).pmf (zStar c)) ≤
      shannonEntropy (condDist (P.map fun x => (Z x, C x)) c)) :
    let J := P.map fun x => (Z x, C x)
    distExpect P (fun x => if Z x ≠ zStar (C x) ∧ F x = true then (1 : ℝ) else 0) ≤
      condEntropy J / Real.logb 2 (1 / pL) ∧
    distExpect P (fun x => if Z x ≠ zStar (C x) ∧ F x = false then (1 : ℝ) else 0) ≤
      condEntropy J := by
  intro J
  have hlog_pos : 0 < Real.logb 2 (1 / pL) := by
    have h1 : 1 < 1 / pL := by
      rw [one_lt_div hpL_pos]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact Real.logb_pos (by norm_num) h1
  have hqc_eq : ∀ c, 0 < J.snd.pmf c →
      distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c then (1 : ℝ) else 0) =
        J.snd.pmf c * (1 - (condDist J c).pmf (zStar c)) := by
    intro c hpc_pos
    have hnum : (condDist J c).pmf (zStar c) =
        distExpect P (fun x => if C x = c ∧ Z x = zStar c then (1 : ℝ) else 0) / J.snd.pmf c := by
      rw [condDist_pmf _ hpc_pos]
      congr 1; simp only [J, ProbDist.map, distExpect]
      apply Finset.sum_congr rfl; intro x _
      by_cases h1 : C x = c <;> by_cases h2 : Z x = zStar c <;> simp [h1, h2]
    rw [hnum, one_sub_div hpc_pos.ne', mul_div_cancel₀ _ hpc_pos.ne', map_snd_pmf_eq_distExpect, ← distExpect_sub]
    apply Finset.sum_congr rfl; intro x _; congr 1
    by_cases h1 : C x = c <;> by_cases h2 : Z x = zStar c <;> simp [h1, h2]
  constructor
  · have hlhs : distExpect P (fun x => if Z x ≠ zStar (C x) ∧ F x = true then (1 : ℝ) else 0) =
        ∑ c : β, distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = true then (1 : ℝ) else 0) := by
      unfold distExpect; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single (C x)]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, condEntropy_eq_expect, distExpect, Finset.sum_div]
    apply Finset.sum_le_sum; intro c _
    by_cases hpc : J.snd.pmf c = 0
    · have hle : distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = true then (1 : ℝ) else 0) ≤
          distExpect P (fun x => if C x = c ∧ F x = true then (1 : ℝ) else 0) :=
        distExpect_mono _ fun x => by split_ifs <;> simp_all
      rw [(hIndep c).1, hpc, mul_zero] at hle
      rw [hpc, zero_mul, zero_div]; exact hle
    · have hpc_pos : 0 < J.snd.pmf c := lt_of_le_of_ne (J.snd.nonneg c) (Ne.symm hpc)
      set num := distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = true then (1 : ℝ) else 0)
      set q1 := num / (pL * J.snd.pmf c)
      have hq1_nn : 0 ≤ q1 := div_nonneg
        ((distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num) (by positivity)
      have hq1_le1 : q1 ≤ 1 := by
        rw [div_le_one (by positivity), ← (hIndep c).1]
        exact distExpect_mono _ fun x => by split_ifs <;> simp_all
      have hpq1_le_qc : pL * q1 ≤ 1 - (condDist J c).pmf (zStar c) := by
        have h1 : pL * q1 = num / J.snd.pmf c := by dsimp [q1]; field_simp [hpL_pos.ne', hpc_pos.ne']
        have h2 : 1 - (condDist J c).pmf (zStar c) =
            distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c then (1 : ℝ) else 0) / J.snd.pmf c := by
          rw [hqc_eq c hpc_pos, mul_div_cancel_left₀ _ hpc_pos.ne']
        rw [h1, h2]
        apply div_le_div_of_nonneg_right _ hpc_pos.le
        exact distExpect_mono _ fun x => by split_ifs <;> simp_all
      have hphi_le : pL * q1 * Real.logb 2 (1 / pL) ≤ phiEnt (pL * q1) := by
        by_cases hq0 : q1 = 0
        · simp [hq0, phiEnt]
        · have hq1_pos : 0 < q1 := lt_of_le_of_ne hq1_nn (Ne.symm hq0)
          have hpq_pos : 0 < pL * q1 := mul_pos hpL_pos hq1_pos
          have hpq_le : pL * q1 ≤ (Real.exp 1)⁻¹ := by
            rw [← one_div]; exact (mul_le_of_le_one_right hpL_pos.le hq1_le1).trans hpL_le
          rw [phiEnt, ite_eq_right (not_le.mpr hpq_pos), ite_eq_left hpq_le]
          apply mul_le_mul_of_nonneg_left _ hpq_pos.le
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hpq_pos (mul_le_of_le_one_right hpL_pos.le hq1_le1)
      have hent := (hphi_le.trans (phiEnt_mono (mul_nonneg hpL_pos.le hq1_nn) hpq1_le_qc)).trans (hz2 c)
      rw [le_div_iff₀ hlog_pos]
      have hnum_eq : num = pL * q1 * J.snd.pmf c := by dsimp [q1]; field_simp [hpL_pos.ne', hpc_pos.ne']
      rw [hnum_eq]; nlinarith only [hent, hpc_pos]
  · have hlhs : distExpect P (fun x => if Z x ≠ zStar (C x) ∧ F x = false then (1 : ℝ) else 0) =
        ∑ c : β, distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = false then (1 : ℝ) else 0) := by
      unfold distExpect; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single (C x)]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, condEntropy_eq_expect, distExpect]
    apply Finset.sum_le_sum; intro c _
    by_cases hpc : J.snd.pmf c = 0
    · have hle : distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = false then (1 : ℝ) else 0) ≤
          distExpect P (fun x => if C x = c ∧ F x = false then (1 : ℝ) else 0) :=
        distExpect_mono _ fun x => by split_ifs <;> simp_all
      rw [(hIndep c).2, hpc, mul_zero] at hle
      rw [hpc, zero_mul]; exact hle
    · have hpc_pos : 0 < J.snd.pmf c := lt_of_le_of_ne (J.snd.nonneg c) (Ne.symm hpc)
      have hle1 : distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c ∧ F x = false then (1 : ℝ) else 0) ≤
          distExpect P (fun x => if C x = c ∧ Z x ≠ zStar c then (1 : ℝ) else 0) :=
        distExpect_mono _ fun x => by split_ifs <;> simp_all
      calc _ ≤ J.snd.pmf c * (1 - (condDist J c).pmf (zStar c)) := by rw [← hqc_eq c hpc_pos]; exact hle1
        _ ≤ J.snd.pmf c * shannonEntropy (condDist J c) := mul_le_mul_of_nonneg_left (hz1 c) hpc_pos.le

set_option maxHeartbeats 800000 in
/-- Per-block coupling inequality (core of Lemma 5 Part 2). -/
private theorem blockZeta_le_condEntropy {T N : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    (h2Lε : 2 * (L : ℝ) * ε < 1)
    (hpL_le : 1 - (1 - ε) ^ (L / 2) ≤ 1 / Real.exp 1)
    {r : Fin K} (hr : r ∈ goodBlocks strat.schedule off L K hK) :
    let pL := 1 - (1 - ε) ^ (L / 2)
    blockZeta strat off L K hK r hε0.le hε1.le ≤
      condEntropy ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
        (heardAliceBlock strat off L K hK r xye,
          ((xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
            erasuresOn (bobSlots strat.schedule) xye.2),
           fun j : Fin (blockStart off L r.val) =>
            heardAlice strat xye ⟨j.val, lt_of_lt_of_le j.isLt (blockStart_le hK r)⟩))) *
      (1 / (pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε)) +
       1 / ((1 - pL) * (1 - 2 * (L : ℝ) * ε))) := by
  intro pL
  have hε : 0 ≤ ε := hε0.le
  have hε' : ε ≤ 1 := hε1.le
  have hL2_pos : 0 < L / 2 := by omega
  have hpL_pos : 0 < pL := by
    have h1 : (1 - ε) ^ (L / 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) hL2_pos.ne'
    dsimp [pL]; linarith
  have h1mpL_pos : 0 < 1 - pL := by
    have h1 : 0 < (1 - ε) ^ (L / 2) := pow_pos (by linarith) _
    dsimp [pL]; linarith
  have h1m2Lε_pos : 0 < 1 - 2 * (L : ℝ) * ε := by linarith
  have hlog_pL_pos : 0 < Real.logb 2 (1 / pL) := by
    have h1 : 1 < 1 / pL := by
      rw [one_lt_div hpL_pos]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact Real.logb_pos (by norm_num) h1
  set A := firstHalfAlice strat.schedule off L r.val
  have hA_card : A.card = L / 2 := firstHalfAlice_card strat.schedule off L K hLeven hL hK hr
  set B : Finset (Fin N) := Finset.univ.filter (inBlock off L r.val)
  have hB_card : B.card = 2 * L := by
    symm; rw [← Fintype.card_fin (2 * L)]
    apply Finset.card_bij (fun (j : Fin (2 * L)) _ =>
      (⟨blockStart off L r.val + j.val, block_slot_lt hK r j.isLt⟩ : Fin N))
    · intro j _; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, inBlock]
      exact ⟨by omega, by have := j.isLt; omega⟩
    · intro j1 _ j2 _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
    · intro t ht; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, inBlock] at ht
      exact ⟨⟨t.val - blockStart off L r.val, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change blockStart off L r.val + (t.val - blockStart off L r.val) = t.val; omega)⟩
  have hA_sub_B : A ⊆ B := by
    intro t ht
    have ⟨hfh, _⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hfh.1, by have := hfh.2; omega⟩⟩
  let Cr := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    ((xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
      erasuresOn (bobSlots strat.schedule) xye.2),
     fun j : Fin (blockStart off L r.val) =>
      heardAlice strat xye ⟨j.val, lt_of_lt_of_le j.isLt (blockStart_le hK r)⟩)
  let Zr := fun xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
    heardAliceBlock strat off L K hK r xye
  let Fr : (Fin N → Bool) → Bool := fun e => decide (∃ t ∈ A, e t = true)
  let J := (jointLaw T N ε hε hε').map fun xye => (Zr xye, Cr xye)
  have hmode : ∀ c, ∃ zStar : Fin (2 * L) → Option Bool,
      (1 - (condDist J c).pmf zStar) ≤ shannonEntropy (condDist J c) ∧
      phiEnt (1 - (condDist J c).pmf zStar) ≤ shannonEntropy (condDist J c) := by
    intro c
    obtain ⟨zStar, h1, h2, _⟩ := exists_mode_phiEnt_le (condDist J c)
    exact ⟨zStar, h1, h2⟩
  choose zStar hzStar1 hzStar2 using hmode
  have hCr_indep_A : ∀ xy (e1 e2 : Fin N → Bool),
      (∀ t : Fin N, t ∉ A → e1 t = e2 t) → Cr (xy, e1) = Cr (xy, e2) := by
    intro xy e1 e2 heq
    apply Prod.ext
    · apply Prod.ext; · rfl
      · apply Prod.ext; · rfl
        · funext t
          have htnotA : t.1 ∉ A := by
            intro hmem
            have h1 := (Finset.mem_filter.mp t.2).2
            have h2 := (Finset.mem_filter.mp hmem).2.2
            rw [h1] at h2; exact Bool.noConfusion h2
          exact heq t.1 htnotA
    · funext j
      have hrun := run_eq_of_mask_eq_lt strat xy.1 xy.2 e1 e2 (blockStart off L r.val)
        (blockStart_le hK r)
        (fun t ht => heq t (fun hmem => by have := (Finset.mem_filter.mp hmem).2.1.1; omega))
      dsimp only [Cr]
      unfold heardAlice; unfold heard
      have h1 := strat.run_castLE xy.1 xy.2 e1 (blockStart_le hK r) le_rfl j
      have h2 := strat.run_castLE xy.1 xy.2 e2 (blockStart_le hK r) le_rfl j
      have hcast : Fin.castLE (blockStart_le hK r) j =
          (⟨j.val, lt_of_lt_of_le j.isLt (blockStart_le hK r)⟩ : Fin N) := Fin.ext rfl
      rw [hcast] at h1 h2
      simp only [Fin.castLE_refl, id_eq]
      rw [h1, h2, hrun]
  have hFr_false_prob : ∑ eA : {t : Fin N // t ∈ A} → Bool,
      (∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t)) *
      (if ∀ t : {t : Fin N // t ∈ A}, eA t = false then (1 : ℝ) else 0) = 1 - pL := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [ProbDist.bernoulli, Finset.prod_const, Fintype.card_coe, hA_card, pL]
    · intro eA _ hne
      have hnot : ¬ ∀ t : {t : Fin N // t ∈ A}, eA t = false := fun hall => hne (funext hall)
      rw [ite_eq_right hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hFr_sum_one : ∑ eA : {t : Fin N // t ∈ A} → Bool,
      ∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => (ProbDist.bernoulli ε hε hε').sum_one
  have hFr_true_prob : ∑ eA : {t : Fin N // t ∈ A} → Bool,
      (∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t)) *
      (if ∃ t : {t : Fin N // t ∈ A}, eA t = true then (1 : ℝ) else 0) = pL := by
    have hadd : (∑ eA : {t : Fin N // t ∈ A} → Bool,
        (∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t)) *
        (if ∃ t : {t : Fin N // t ∈ A}, eA t = true then (1 : ℝ) else 0)) +
        (∑ eA : {t : Fin N // t ∈ A} → Bool,
        (∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t)) *
        (if ∀ t : {t : Fin N // t ∈ A}, eA t = false then (1 : ℝ) else 0)) =
        ∑ eA : {t : Fin N // t ∈ A} → Bool,
          ∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro eA _
      by_cases hex : ∃ t : {t : Fin N // t ∈ A}, eA t = true
      · have hnot : ¬ ∀ t : {t : Fin N // t ∈ A}, eA t = false := by
          obtain ⟨t, ht⟩ := hex; intro hall; have := hall t; rw [ht] at this; exact Bool.noConfusion this
        rw [ite_eq_left hex, ite_eq_right hnot, mul_one, mul_zero, add_zero]
      · have hall : ∀ t : {t : Fin N // t ∈ A}, eA t = false := by
          intro t; exact Bool.eq_false_iff.mpr fun ht => hex ⟨t, ht⟩
        rw [ite_eq_right hex, ite_eq_left hall, mul_zero, mul_one, zero_add]
    rw [hFr_sum_one] at hadd
    linarith
  have hswap : ∀ (F : (TreeInput T 0 × TreeInput T 1) → (Fin N → Bool) → ℝ),
      maskExpect ε hε hε' (fun e => distExpect (treeLaw T) (fun xy => F xy e)) =
      distExpect (treeLaw T) (fun xy => maskExpect ε hε hε' (fun e => F xy e)) := by
    intro F; unfold maskExpect distExpect
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xy _
    apply Finset.sum_congr rfl; intro e _; ring
  have hCr_Fr_indep : ∀ c,
      distExpect (jointLaw T N ε hε hε') (fun xye => if Cr xye = c ∧ Fr xye.2 = true then (1 : ℝ) else 0) =
        pL * J.snd.pmf c ∧
      distExpect (jointLaw T N ε hε hε') (fun xye => if Cr xye = c ∧ Fr xye.2 = false then (1 : ℝ) else 0) =
        (1 - pL) * J.snd.pmf c := by
    intro c
    have hJ_c : J.snd.pmf c = distExpect (jointLaw T N ε hε hε') (fun xye => if Cr xye = c then (1 : ℝ) else 0) := by
      convert map_snd_pmf_eq_distExpect (jointLaw T N ε hε hε') Zr Cr c
    have hsplit_any : ∀ (fA : ({t : Fin N // t ∈ A} → Bool) → ℝ),
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          fA (fun t => xye.2 t.1) * (if Cr xye = c then (1 : ℝ) else 0)) =
        (∑ eA : {t : Fin N // t ∈ A} → Bool,
          (∏ t : {t : Fin N // t ∈ A}, (ProbDist.bernoulli ε hε hε').pmf (eA t)) * fA eA) *
        distExpect (jointLaw T N ε hε hε') (fun xye => if Cr xye = c then (1 : ℝ) else 0) := by
      intro fA
      rw [distExpect_jointLaw_eq_maskExpect, distExpect_jointLaw_eq_maskExpect]
      rw [hswap, hswap, ← distExpect_const_mul]
      apply Finset.sum_congr rfl; intro xy _
      congr 1
      let gC : ({t : Fin N // t ∉ A} → Bool) → ℝ := fun eC =>
        if Cr (xy, fun t => if h : t ∈ A then false else eC ⟨t, h⟩) = c then 1 else 0
      have hCr_gC : ∀ e : Fin N → Bool, (if Cr (xy, e) = c then (1 : ℝ) else 0) = gC (fun t => e t.1) := by
        intro e; dsimp only [gC]
        have heq := hCr_indep_A xy e (fun t => if h : t ∈ A then false else e t) (fun t ht => by simp [ht])
        rw [heq]
      simp_rw [hCr_gC]
      rw [mask_split_prob hε hε' A fA gC]
      have h1 := mask_split_prob hε hε' A (fun _ => (1 : ℝ)) gC
      simp only [one_mul, mul_one] at h1
      rw [h1, hFr_sum_one, one_mul]
    constructor
    · rw [hJ_c, ← hFr_true_prob, ← hsplit_any]
      apply Finset.sum_congr rfl; intro xye _; congr 1
      by_cases h1 : Cr xye = c <;> by_cases h2 : ∃ t : {t : Fin N // t ∈ A}, xye.2 t.1 = true
      · have hFr1 : Fr xye.2 = true := by
          obtain ⟨⟨t, ht⟩, h2⟩ := h2; simp [Fr]; exact ⟨t, ht, h2⟩
        simp [h1, h2, hFr1]
      · have hFr0 : Fr xye.2 = false := by
          simp only [Fr, decide_eq_false_iff_not]; rintro ⟨t, ht, h2'⟩; exact h2 ⟨⟨t, ht⟩, h2'⟩
        simp [h1, h2, hFr0]
      · simp [h1, h2]
      · simp [h1, h2]
    · rw [hJ_c, ← hFr_false_prob, ← hsplit_any]
      apply Finset.sum_congr rfl; intro xye _; congr 1
      by_cases h1 : Cr xye = c <;> by_cases h2 : ∀ t : {t : Fin N // t ∈ A}, xye.2 t.1 = false
      · have hFr0 : Fr xye.2 = false := by
          simp only [Fr, decide_eq_false_iff_not]; rintro ⟨t, ht, h2'⟩
          have := h2 ⟨t, ht⟩; rw [h2'] at this; exact Bool.noConfusion this
        simp [h1, h2, hFr0]
      · have hnot2 : ¬ ∀ t : {t : Fin N // t ∈ A}, xye.2 t.1 = false := h2
        have hFr1 : Fr xye.2 = true := by
          simp only [Fr, decide_eq_true_eq]
          push Not at h2; obtain ⟨⟨t, ht⟩, h2'⟩ := h2
          exact ⟨t, ht, Bool.eq_true_of_not_eq_false h2'⟩
        dsimp only
        rw [ite_eq_right hnot2, ite_eq_left h1, zero_mul, ite_eq_right (fun h => by rw [h.2] at hFr1; exact Bool.noConfusion hFr1)]
      · simp [h1]
      · simp [h1]
  obtain ⟨hbound_F1', hbound_F0'⟩ := mode_F1_F0_bounds (jointLaw T N ε hε hε') Zr Cr (fun xye => Fr xye.2)
    hpL_pos hpL_le (fun c => by convert hCr_Fr_indep c) zStar hzStar1 hzStar2
  have hbound_F1 : distExpect (jointLaw T N ε hε hε')
      (fun xye => if Zr xye ≠ zStar (Cr xye) ∧ Fr xye.2 = true then (1 : ℝ) else 0) ≤
      condEntropy J / Real.logb 2 (1 / pL) := by convert hbound_F1'
  have hbound_F0 : distExpect (jointLaw T N ε hε hε')
      (fun xye => if Zr xye ≠ zStar (Cr xye) ∧ Fr xye.2 = false then (1 : ℝ) else 0) ≤
      condEntropy J := by convert hbound_F0'
  have hCr_W01 : ∀ xy e (tStar : Fin N), tStar ∈ A →
      Cr (xy, maskW1 off L r.val e tStar) = Cr (xy, maskW0 off L r.val e) := by
    intro xy e tStar htStar
    apply hCr_indep_A
    intro t ht
    have hne : t ≠ tStar := fun h => ht (h ▸ htStar)
    simp [maskW0, maskW1, hne]
  have htri : blockZeta strat off L K hK r hε hε' ≤
      ((1 / (A.card : ℝ)) * ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0)) +
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW0 off L r.val xye.2) ≠ zStar (Cr (xye.1, maskW0 off L r.val xye.2))
        then (1 : ℝ) else 0) := by
    unfold blockZeta
    set f1 : Fin N → ℝ := fun tStar =>
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
        then (1 : ℝ) else 0)
    set f0 : ℝ :=
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW0 off L r.val xye.2) ≠ zStar (Cr (xye.1, maskW0 off L r.val xye.2))
        then (1 : ℝ) else 0)
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by rw [hA_card]; exact_mod_cast hL2_pos
    have hsum_le : ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ Zr (xye.1, maskW0 off L r.val xye.2)
          then (1 : ℝ) else 0) ≤
        ∑ tStar ∈ A, (f1 tStar + f0) := by
      apply Finset.sum_le_sum; intro tStar htStar
      dsimp only [f1, f0]
      rw [← distExpect_add]
      apply distExpect_mono; intro xye
      have hce := hCr_W01 xye.1 xye.2 tStar htStar
      by_cases h1 : Zr (xye.1, maskW1 off L r.val xye.2 tStar) = zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar)) <;>
      by_cases h2 : Zr (xye.1, maskW0 off L r.val xye.2) = zStar (Cr (xye.1, maskW0 off L r.val xye.2))
      · have heq : Zr (xye.1, maskW1 off L r.val xye.2 tStar) = Zr (xye.1, maskW0 off L r.val xye.2) := by
          rw [h1, h2, hce]
        rw [ite_eq_right (not_not.mpr heq), ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2)]; norm_num
      · rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2]
        by_cases h12 : Zr (xye.1, maskW1 off L r.val xye.2 tStar) = Zr (xye.1, maskW0 off L r.val xye.2)
        · rw [ite_eq_right (not_not.mpr h12)]; norm_num
        · rw [ite_eq_left h12]; norm_num
      · rw [ite_eq_left h1, ite_eq_right (not_not.mpr h2)]
        by_cases h12 : Zr (xye.1, maskW1 off L r.val xye.2 tStar) = Zr (xye.1, maskW0 off L r.val xye.2)
        · rw [ite_eq_right (not_not.mpr h12)]; norm_num
        · rw [ite_eq_left h12]; norm_num
      · rw [ite_eq_left h1, ite_eq_left h2]
        by_cases h12 : Zr (xye.1, maskW1 off L r.val xye.2 tStar) = Zr (xye.1, maskW0 off L r.val xye.2)
        · rw [ite_eq_right (not_not.mpr h12)]; norm_num
        · rw [ite_eq_left h12]; norm_num
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hA_pos.le)
    refine hmul.trans (le_of_eq ?_)
    rw [mul_add, one_div, inv_mul_cancel_left₀ hA_pos.ne']
  have hW0_le : (1 - ε) ^ (2 * L) *
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW0 off L r.val xye.2) ≠ zStar (Cr (xye.1, maskW0 off L r.val xye.2))
        then (1 : ℝ) else 0) ≤
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr xye ≠ zStar (Cr xye) ∧ Fr xye.2 = false then (1 : ℝ) else 0) := by
    rw [distExpect_jointLaw_eq_maskExpect, distExpect_jointLaw_eq_maskExpect, hswap, hswap, ← distExpect_const_mul]
    apply distExpect_mono; intro xy
    let g0 : ({t : Fin N // t ∉ B} → Bool) → ℝ := fun eC =>
      let e0 : Fin N → Bool := fun t => if h : t ∈ B then false else eC ⟨t, h⟩
      if Zr (xy, e0) ≠ zStar (Cr (xy, e0)) then 1 else 0
    have hmask0 : ∀ e : Fin N → Bool,
        (if Zr (xy, maskW0 off L r.val e) ≠ zStar (Cr (xy, maskW0 off L r.val e)) then (1 : ℝ) else 0) =
        1 * g0 (fun t => e t.1) := by
      intro e; rw [one_mul]; dsimp only [g0]
      have heq : maskW0 off L r.val e = fun t => if h : t ∈ B then false else e t := by
        funext t; by_cases ht : inBlock off L r.val t
        · have htB : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          simp [maskW0, ht, htB]
        · have htB : t ∉ B := fun h => ht (Finset.mem_filter.mp h).2
          simp [maskW0, ht, htB]
      rw [heq]
    simp_rw [hmask0]
    rw [mask_split_prob hε hε' B (fun _ => (1 : ℝ)) g0]
    have hB_one : ∑ eB : {t : Fin N // t ∈ B} → Bool,
        (∏ t : {t : Fin N // t ∈ B}, (ProbDist.bernoulli ε hε hε').pmf (eB t)) * 1 = 1 := by
      simp_rw [mul_one]; rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => (ProbDist.bernoulli ε hε hε').sum_one
    rw [hB_one, one_mul]
    have hle_S0 : maskExpect ε hε hε' (fun e =>
        (if ∀ t : {t : Fin N // t ∈ B}, e t.1 = false then (1 : ℝ) else 0) * g0 (fun t => e t.1)) ≤
        maskExpect ε hε hε' (fun e =>
          if Zr (xy, e) ≠ zStar (Cr (xy, e)) ∧ Fr e = false then (1 : ℝ) else 0) := by
      apply maskExpect_mono; intro e
      by_cases hall : ∀ t : {t : Fin N // t ∈ B}, e t.1 = false
      · have heq : e = fun t => if h : t ∈ B then false else e t := by
          funext t; by_cases ht : t ∈ B
          · simp [ht, hall ⟨t, ht⟩]
          · simp [ht]
        have hFr0 : Fr e = false := by
          simp only [Fr, decide_eq_false_iff_not]; rintro ⟨t, htA, het⟩
          have := hall ⟨t, hA_sub_B htA⟩; rw [het] at this; exact Bool.noConfusion this
        simp only [hall, ↓reduceIte, one_mul, g0]
        rw [← heq]; simp [hFr0]
      · simp only [hall, ↓reduceIte, zero_mul]
        split_ifs <;> norm_num
    refine le_trans ?_ hle_S0
    rw [mask_split_prob hε hε' B (fun eB => if ∀ t : {t : Fin N // t ∈ B}, eB t = false then (1 : ℝ) else 0) g0]
    have hprob0 : ∑ eB : {t : Fin N // t ∈ B} → Bool,
        (∏ t : {t : Fin N // t ∈ B}, (ProbDist.bernoulli ε hε hε').pmf (eB t)) *
        (if ∀ t : {t : Fin N // t ∈ B}, eB t = false then (1 : ℝ) else 0) = (1 - ε) ^ (2 * L) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [ProbDist.bernoulli, Finset.prod_const, Fintype.card_coe, hB_card]
      · intro eB _ hne
        have hnot : ¬ ∀ t : {t : Fin N // t ∈ B}, eB t = false := fun hall => hne (funext hall)
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprob0]
  have hW1_le : ε * (1 - ε) ^ (2 * L - 1) *
      ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0) ≤
      distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr xye ≠ zStar (Cr xye) ∧ Fr xye.2 = true then (1 : ℝ) else 0) := by
    simp_rw [distExpect_jointLaw_eq_maskExpect, hswap]
    rw [← distExpect_finset_sum, ← distExpect_const_mul]
    apply distExpect_mono; intro xy
    have hterm_eq : ∀ tStar ∈ A,
        ε * (1 - ε) ^ (2 * L - 1) *
          maskExpect ε hε hε' (fun e =>
            if Zr (xy, maskW1 off L r.val e tStar) ≠ zStar (Cr (xy, maskW1 off L r.val e tStar))
            then (1 : ℝ) else 0) =
        maskExpect ε hε hε' (fun e =>
          if (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) ∧ Zr (xy, e) ≠ zStar (Cr (xy, e))
          then (1 : ℝ) else 0) := by
      intro tStar htStar
      let g1 : ({t : Fin N // t ∉ B} → Bool) → ℝ := fun eC =>
        let e1 : Fin N → Bool := fun t => if t = tStar then true else if h : t ∈ B then false else eC ⟨t, h⟩
        if Zr (xy, e1) ≠ zStar (Cr (xy, e1)) then 1 else 0
      have hm1 : ∀ e : Fin N → Bool,
          (if Zr (xy, maskW1 off L r.val e tStar) ≠ zStar (Cr (xy, maskW1 off L r.val e tStar)) then (1 : ℝ) else 0) =
          1 * g1 (fun t => e t.1) := by
        intro e; rw [one_mul]; dsimp only [g1]
        have heq : maskW1 off L r.val e tStar = fun t => if t = tStar then true else if h : t ∈ B then false else e t := by
          funext t; by_cases hts : t = tStar
          · simp [maskW1, hts]
          · by_cases ht : inBlock off L r.val t
            · have htB : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
              simp [maskW1, hts, ht, htB]
            · have htB : t ∉ B := fun h => ht (Finset.mem_filter.mp h).2
              simp [maskW1, hts, ht, htB]
        rw [heq]
      have hm2 : ∀ e : Fin N → Bool,
          (if (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) ∧ Zr (xy, e) ≠ zStar (Cr (xy, e)) then (1 : ℝ) else 0) =
          (if e tStar = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → e t.1 = false then (1 : ℝ) else 0) *
            g1 (fun t => e t.1) := by
        intro e
        by_cases hS1 : e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false
        · have hS1' : e tStar = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → e t.1 = false :=
            ⟨hS1.1, fun t hne => hS1.2 t.1 t.2 hne⟩
          have heq : e = fun t => if t = tStar then true else if h : t ∈ B then false else e t := by
            funext t; by_cases hts : t = tStar
            · subst hts; simp [hS1.1]
            · by_cases htB : t ∈ B
              · simp [hts, htB, hS1.2 t htB hts]
              · simp [hts, htB]
          dsimp only [g1]
          rw [ite_eq_left hS1', one_mul, ← heq]
          by_cases hne : Zr (xy, e) ≠ zStar (Cr (xy, e))
          · rw [ite_eq_left ⟨hS1, hne⟩, ite_eq_left hne]
          · rw [ite_eq_right (fun h => hne h.2), ite_eq_right hne]
        · have hS1' : ¬ (e tStar = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → e t.1 = false) :=
            fun ⟨h1, h2⟩ => hS1 ⟨h1, fun t ht hne => h2 ⟨t, ht⟩ hne⟩
          rw [ite_eq_right (fun h => hS1 h.1), ite_eq_right hS1', zero_mul]
      simp_rw [hm1, hm2]
      rw [mask_split_prob hε hε' B (fun _ => (1 : ℝ)) g1]
      have hB_one : ∑ eB : {t : Fin N // t ∈ B} → Bool,
          (∏ t : {t : Fin N // t ∈ B}, (ProbDist.bernoulli ε hε hε').pmf (eB t)) * 1 = 1 := by
        simp_rw [mul_one]; rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => (ProbDist.bernoulli ε hε hε').sum_one
      rw [hB_one, one_mul]
      rw [mask_split_prob hε hε' B
        (fun eB => if eB ⟨tStar, hA_sub_B htStar⟩ = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → eB t = false then (1 : ℝ) else 0) g1]
      congr 1
      let eStar : {t : Fin N // t ∈ B} → Bool := fun t => decide (t.1 = tStar)
      rw [Finset.sum_eq_single eStar]
      · have heS : eStar ⟨tStar, hA_sub_B htStar⟩ = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → eStar t = false :=
          ⟨by simp [eStar], fun t hne => by simp [eStar, hne]⟩
        rw [ite_eq_left heS, mul_one]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨tStar, hA_sub_B htStar⟩ : {t : Fin N // t ∈ B}))]
        have hfirst : (ProbDist.bernoulli ε hε hε').pmf (eStar ⟨tStar, hA_sub_B htStar⟩) = ε := by
          simp [eStar, ProbDist.bernoulli]
        have hrest : ∏ t ∈ Finset.univ.erase (⟨tStar, hA_sub_B htStar⟩ : {t : Fin N // t ∈ B}),
            (ProbDist.bernoulli ε hε hε').pmf (eStar t) = (1 - ε) ^ (2 * L - 1) := by
          have hcongr : ∏ t ∈ Finset.univ.erase (⟨tStar, hA_sub_B htStar⟩ : {t : Fin N // t ∈ B}),
              (ProbDist.bernoulli ε hε hε').pmf (eStar t) =
              ∏ _ ∈ Finset.univ.erase (⟨tStar, hA_sub_B htStar⟩ : {t : Fin N // t ∈ B}), (1 - ε) := by
            apply Finset.prod_congr rfl; intro t ht
            have hne : t.1 ≠ tStar := fun h => (Finset.mem_erase.mp ht).1 (Subtype.ext h)
            simp [eStar, hne, ProbDist.bernoulli]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_coe, hB_card]
        rw [hfirst, hrest]
      · intro eB _ hne
        have hnot : ¬ (eB ⟨tStar, hA_sub_B htStar⟩ = true ∧ ∀ t : {t : Fin N // t ∈ B}, t.1 ≠ tStar → eB t = false) := by
          rintro ⟨h1, h2⟩; apply hne; funext t
          by_cases h : t.1 = tStar
          · have : t = ⟨tStar, hA_sub_B htStar⟩ := Subtype.ext h
            subst this; simp [eStar, h1]
          · simp [eStar, h, h2 t h]
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.mul_sum]
    calc ∑ tStar ∈ A, ε * (1 - ε) ^ (2 * L - 1) * maskExpect ε hε hε' _
        = ∑ tStar ∈ A, maskExpect ε hε hε' (fun e =>
            if (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) ∧ Zr (xy, e) ≠ zStar (Cr (xy, e))
            then (1 : ℝ) else 0) := Finset.sum_congr rfl hterm_eq
      _ = maskExpect ε hε hε' (fun e => ∑ tStar ∈ A,
            if (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) ∧ Zr (xy, e) ≠ zStar (Cr (xy, e))
            then (1 : ℝ) else 0) := by
          unfold maskExpect; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
      _ ≤ maskExpect ε hε hε' (fun e => if Zr (xy, e) ≠ zStar (Cr (xy, e)) ∧ Fr e = true then (1 : ℝ) else 0) := by
          apply maskExpect_mono; intro e
          by_cases hex : ∃ tStar ∈ A, e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false
          · obtain ⟨t0, ht0A, ht0_true, ht0_rest⟩ := hex
            have hFr1 : Fr e = true := by simp [Fr]; exact ⟨t0, ht0A, ht0_true⟩
            rw [Finset.sum_eq_single t0]
            · by_cases hne : Zr (xy, e) ≠ zStar (Cr (xy, e))
              · rw [ite_eq_left ⟨⟨ht0_true, ht0_rest⟩, hne⟩, ite_eq_left ⟨hne, hFr1⟩]
              · rw [ite_eq_right (fun h => hne h.2), ite_eq_right (fun h => hne h.1)]
            · intro t1 ht1A hne
              have hfalse : e t1 = false := ht0_rest t1 (hA_sub_B ht1A) hne
              rw [ite_eq_right (fun h => by rw [h.1.1] at hfalse; exact Bool.noConfusion hfalse)]
            · intro h; exact absurd ht0A h
          · push Not at hex
            have h0 : (∑ tStar ∈ A, if (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) ∧ Zr (xy, e) ≠ zStar (Cr (xy, e)) then (1 : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro tStar htStar
              have hnot : ¬ (e tStar = true ∧ ∀ t ∈ B, t ≠ tStar → e t = false) := fun ⟨h1, h2⟩ => by
                obtain ⟨t, htB, hne, htne⟩ := hex tStar htStar h1
                exact htne (h2 t htB hne)
              rw [ite_eq_right (fun h => hnot h.1)]
            rw [h0]; split_ifs <;> norm_num
  have hpow0_ge : (1 - pL) * (1 - 2 * (L : ℝ) * ε) ≤ (1 - ε) ^ (2 * L) := by
    have h1 : (1 - ε) ^ (2 * L) = (1 - pL) * (1 - ε) ^ (2 * L - L / 2) := by
      dsimp [pL]; rw [sub_sub_cancel, ← pow_add]; congr 1; omega
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ h1mpL_pos.le
    have h2 := one_sub_mul_le_pow hε hε' (2 * L - L / 2)
    have h3 : ((2 * L - L / 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 2 * L - L / 2 ≤ 2 * L)
    nlinarith only [h2, h3, hε]
  have hpow1_ge : pL * (1 - 2 * (L : ℝ) * ε) ≤ (A.card : ℝ) * ε * (1 - ε) ^ (2 * L - 1) := by
    rw [hA_card]
    have hpL_ub : pL ≤ ((L / 2 : ℕ) : ℝ) * ε := one_sub_pow_le_mul hε hε' (L / 2)
    have hpow_lb : 1 - 2 * (L : ℝ) * ε ≤ (1 - ε) ^ (2 * L - 1) := by
      have h2 := one_sub_mul_le_pow hε hε' (2 * L - 1)
      have h3 : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 2 * L - 1 ≤ 2 * L)
      nlinarith only [h2, h3, hε]
    nlinarith only [hpL_ub, hpow_lb, h1m2Lε_pos, hpL_pos]
  have hW0_term : distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW0 off L r.val xye.2) ≠ zStar (Cr (xye.1, maskW0 off L r.val xye.2))
        then (1 : ℝ) else 0) ≤
      condEntropy J / ((1 - pL) * (1 - 2 * (L : ℝ) * ε)) := by
    have hnn : 0 ≤ distExpect (jointLaw T N ε hε hε') (fun xye =>
        if Zr (xye.1, maskW0 off L r.val xye.2) ≠ zStar (Cr (xye.1, maskW0 off L r.val xye.2))
        then (1 : ℝ) else 0) :=
      (distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
    rw [le_div_iff₀ (mul_pos h1mpL_pos h1m2Lε_pos)]
    have h1 := mul_le_mul_of_nonneg_right hpow0_ge hnn
    linarith only [h1, hW0_le, hbound_F0]
  have hW1_term : (1 / (A.card : ℝ)) * ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0) ≤
      condEntropy J / (pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε)) := by
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by rw [hA_card]; exact_mod_cast hL2_pos
    have hnn : 0 ≤ (1 / (A.card : ℝ)) * ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0) := by
      apply mul_nonneg (div_nonneg zero_le_one hA_pos.le)
      apply Finset.sum_nonneg; intro _ _
      exact (distExpect_const _ 0).symm.le.trans <| distExpect_mono _ fun _ => by split_ifs <;> norm_num
    have hstep1 : pL * (1 - 2 * (L : ℝ) * ε) * ((1 / (A.card : ℝ)) * ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0)) ≤ condEntropy J / Real.logb 2 (1 / pL) := by
      have h1 := mul_le_mul_of_nonneg_right hpow1_ge hnn
      set S1 : ℝ := ∑ tStar ∈ A,
        distExpect (jointLaw T N ε hε hε') (fun xye =>
          if Zr (xye.1, maskW1 off L r.val xye.2 tStar) ≠ zStar (Cr (xye.1, maskW1 off L r.val xye.2 tStar))
          then (1 : ℝ) else 0)
      have hrew : ((A.card : ℝ) * ε * (1 - ε) ^ (2 * L - 1)) * ((1 / (A.card : ℝ)) * S1) =
          ε * (1 - ε) ^ (2 * L - 1) * S1 := by
        calc ((A.card : ℝ) * ε * (1 - ε) ^ (2 * L - 1)) * ((1 / (A.card : ℝ)) * S1)
            = ((A.card : ℝ) * (1 / (A.card : ℝ))) * (ε * (1 - ε) ^ (2 * L - 1) * S1) := by ring
          _ = 1 * (ε * (1 - ε) ^ (2 * L - 1) * S1) := by rw [mul_one_div_cancel hA_pos.ne']
          _ = ε * (1 - ε) ^ (2 * L - 1) * S1 := one_mul _
      rw [hrew] at h1
      exact (h1.trans hW1_le).trans hbound_F1
    rw [le_div_iff₀ (mul_pos (mul_pos hpL_pos hlog_pL_pos) h1m2Lε_pos)]
    have hstep2 := (le_div_iff₀ hlog_pL_pos).mp hstep1
    linarith only [hstep2]
  have hsum_comb := add_le_add hW1_term hW0_term
  refine htri.trans (hsum_comb.trans (le_of_eq ?_))
  ring

/-- **Lemma 5 Part 2 (`lem:coupling`): Disjoint-block coupling bound.**
For any `ε ∈ (0, 1)` and even `L ≥ 2` with `2 * L * ε < 1` and `p_L := 1 - (1 - ε)^(L / 2) ≤ 1 / e`,
if `H(Y_A | X, P, E_B) ≤ Δ`, then
`∑ r ∈ R_good, ζ_r ≤ Δ / (p_L * log_2(1 / p_L) * (1 - 2*L*ε)) + Δ / ((1 - p_L) * (1 - 2*L*ε))`. -/
theorem disjoint_block_coupling {T N : ℕ} {ε Δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L K : ℕ) (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N)
    (h2Lε : 2 * (L : ℝ) * ε < 1)
    (hpL_le : 1 - (1 - ε) ^ (L / 2) ≤ 1 / Real.exp 1)
    (hΔ : condEntropy ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
      (heardAlice strat xye,
        (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2,
          erasuresOn (bobSlots strat.schedule) xye.2))) ≤ Δ) :
    let pL := 1 - (1 - ε) ^ (L / 2)
    ∑ r ∈ goodBlocks strat.schedule off L K hK,
      blockZeta strat off L K hK r hε0.le hε1.le ≤
      Δ / (pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε)) +
      Δ / ((1 - pL) * (1 - 2 * (L : ℝ) * ε)) := by
  intro pL
  have hL2_pos : 0 < L / 2 := by omega
  have hpL_pos : 0 < pL := by
    have h1 : (1 - ε) ^ (L / 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) hL2_pos.ne'
    dsimp [pL]; linarith
  have h1mpL_pos : 0 < 1 - pL := by
    have h1 : 0 < (1 - ε) ^ (L / 2) := pow_pos (by linarith) _
    dsimp [pL]; linarith
  have h1m2Lε_pos : 0 < 1 - 2 * (L : ℝ) * ε := by linarith
  have hlog_pL_pos : 0 < Real.logb 2 (1 / pL) := by
    have h1 : 1 < 1 / pL := by
      rw [one_lt_div hpL_pos]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact Real.logb_pos (by norm_num) h1
  have hsum1 := Finset.sum_le_sum fun r hr =>
    blockZeta_le_condEntropy hε0 hε1 strat off L K hLeven hL hK h2Lε hpL_le hr
  rw [← Finset.sum_mul] at hsum1
  have hfac_nn : 0 ≤ 1 / (pL * Real.logb 2 (1 / pL) * (1 - 2 * (L : ℝ) * ε)) +
      1 / ((1 - pL) * (1 - 2 * (L : ℝ) * ε)) := by positivity
  have hchain := (sum_goodBlocks_condEntropy_le hε0.le hε1.le strat off L K hK).trans hΔ
  have hmul := mul_le_mul_of_nonneg_right hchain hfac_nn
  refine (hsum1.trans hmul).trans (le_of_eq ?_)
  ring

/-! #### Lemma 6 (`lem:no-fec`): No Short-Window Forward Error Correction -/

/-- Ordered enumeration `t_0 < t_1 < ... < t_{N_A - 1}` of Alice's slots. -/
noncomputable def aliceSlotEnum {N : ℕ} (s : Fin N → Bool) :
    Fin (aliceSlots s).card ↪o Fin N :=
  (aliceSlots s).orderEmbOfFin rfl

/-- Block-reversing permutation `σ` on `Fin NA` for offset `j : Fin (L + 1)`:
each complete block `[j + q*(L+1), j + q*(L+1) + L]` rotates `[0, ..., L]` to `[1, ..., L, 0]`,
revealing the `L` future slots before the first slot of the block. -/
private def fecPerm (NA L : ℕ) (hL : 1 ≤ L) (j : Fin (L + 1)) : Equiv.Perm (Fin NA) :=
  let isBlk (k : ℕ) : Prop := j.val ≤ k ∧ (k - j.val) / (L + 1) * (L + 1) + j.val + L < NA
  let f : Fin NA → Fin NA := fun k =>
    if h : isBlk k.val then
      let q := (k.val - j.val) / (L + 1)
      let rem := (k.val - j.val) % (L + 1)
      have hq : q * (L + 1) + j.val + L < NA := h.2
      if hlt : rem < L then ⟨j.val + q * (L + 1) + (rem + 1), by omega⟩
      else ⟨j.val + q * (L + 1), by omega⟩
    else k
  let g : Fin NA → Fin NA := fun k =>
    if h : isBlk k.val then
      let q := (k.val - j.val) / (L + 1)
      let rem := (k.val - j.val) % (L + 1)
      have hq : q * (L + 1) + j.val + L < NA := h.2
      if rem = 0 then ⟨j.val + q * (L + 1) + L, by omega⟩
      else ⟨j.val + q * (L + 1) + (rem - 1), by
        have hrem_lt : rem < L + 1 := Nat.mod_lt _ (by omega)
        omega⟩
    else k
  { toFun := f
    invFun := g
    left_inv := fun k => by
      apply Fin.ext
      by_cases h : isBlk k.val
      · have hrem_lt : (k.val - j.val) % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (k.val - j.val) (L + 1)
        have hqmul : (L + 1) * ((k.val - j.val) / (L + 1)) = (k.val - j.val) / (L + 1) * (L + 1) := Nat.mul_comm _ _
        have hk_eq : k.val = j.val + (k.val - j.val) / (L + 1) * (L + 1) + (k.val - j.val) % (L + 1) := by have := h.1; omega
        by_cases hlt : (k.val - j.val) % (L + 1) < L
        · have hf : f k = ⟨j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) + 1), by have := h.2; omega⟩ := by
            simp only [f, h, ↓reduceDIte, hlt]
          have hsub : j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) + 1) - j.val =
              ((k.val - j.val) % (L + 1) + 1) + (L + 1) * ((k.val - j.val) / (L + 1)) := by omega
          have hdiv' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) + 1) - j.val) / (L + 1) =
              (k.val - j.val) / (L + 1) := by
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hmod' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) + 1) - j.val) % (L + 1) =
              (k.val - j.val) % (L + 1) + 1 := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hb' : isBlk (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) + 1)) :=
            ⟨by omega, by rw [hdiv']; exact h.2⟩
          rw [hf]; dsimp only [g]
          simp only [hb', ↓reduceDIte, hdiv', hmod', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          omega
        · have hremL : (k.val - j.val) % (L + 1) = L := by omega
          have hf : f k = ⟨j.val + (k.val - j.val) / (L + 1) * (L + 1), by have := h.2; omega⟩ := by
            simp only [f, h, ↓reduceDIte, hlt]
          have hsub : j.val + (k.val - j.val) / (L + 1) * (L + 1) - j.val = (k.val - j.val) / (L + 1) * (L + 1) :=
            Nat.add_sub_cancel_left _ _
          have hdiv' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) - j.val) / (L + 1) = (k.val - j.val) / (L + 1) := by
            rw [hsub, Nat.mul_div_cancel _ (by omega)]
          have hmod' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) - j.val) % (L + 1) = 0 := by
            rw [hsub, Nat.mul_mod_left]
          have hb' : isBlk (j.val + (k.val - j.val) / (L + 1) * (L + 1)) := ⟨by omega, by rw [hdiv']; exact h.2⟩
          rw [hf]; dsimp only [g]
          simp only [hb', ↓reduceDIte, hdiv', hmod', ↓reduceIte]
          omega
      · simp [f, g, h]
    right_inv := fun k => by
      apply Fin.ext
      by_cases h : isBlk k.val
      · have hrem_lt : (k.val - j.val) % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (k.val - j.val) (L + 1)
        have hqmul : (L + 1) * ((k.val - j.val) / (L + 1)) = (k.val - j.val) / (L + 1) * (L + 1) := Nat.mul_comm _ _
        have hk_eq : k.val = j.val + (k.val - j.val) / (L + 1) * (L + 1) + (k.val - j.val) % (L + 1) := by have := h.1; omega
        by_cases h0 : (k.val - j.val) % (L + 1) = 0
        · have hg : g k = ⟨j.val + (k.val - j.val) / (L + 1) * (L + 1) + L, by have := h.2; omega⟩ := by
            simp only [g, h, ↓reduceDIte, h0, ↓reduceIte]
          have hsub : j.val + (k.val - j.val) / (L + 1) * (L + 1) + L - j.val =
              L + (L + 1) * ((k.val - j.val) / (L + 1)) := by omega
          have hdiv' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + L - j.val) / (L + 1) = (k.val - j.val) / (L + 1) := by
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hmod' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + L - j.val) % (L + 1) = L := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hb' : isBlk (j.val + (k.val - j.val) / (L + 1) * (L + 1) + L) := ⟨by omega, by rw [hdiv']; exact h.2⟩
          rw [hg]; dsimp only [f]
          simp only [hb', ↓reduceDIte, hdiv', hmod', lt_self_iff_false]
          omega
        · have hg : g k = ⟨j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) - 1), by have := h.2; omega⟩ := by
            simp only [g, h, ↓reduceDIte, h0, ↓reduceIte]
          have hsub : j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) - 1) - j.val =
              ((k.val - j.val) % (L + 1) - 1) + (L + 1) * ((k.val - j.val) / (L + 1)) := by omega
          have hdiv' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) - 1) - j.val) / (L + 1) =
              (k.val - j.val) / (L + 1) := by
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hmod' : (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) - 1) - j.val) % (L + 1) =
              (k.val - j.val) % (L + 1) - 1 := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hb' : isBlk (j.val + (k.val - j.val) / (L + 1) * (L + 1) + ((k.val - j.val) % (L + 1) - 1)) :=
            ⟨by omega, by rw [hdiv']; exact h.2⟩
          have hlt' : (k.val - j.val) % (L + 1) - 1 < L := by omega
          rw [hg]; dsimp only [f]
          simp only [hb', ↓reduceDIte, hdiv', hmod', hlt']
          omega
      · simp [f, g, h] }

set_option maxHeartbeats 600000 in
/-- **Lemma 6 (`lem:no-fec`): No short-window forward error correction.**
Listing Alice's slots as `t_0 < t_1 < ... < t_{N_A - 1}`, for every integer `L ≥ 1` and
every deterministic strategy `strat` on `π_tree` with even `T` and average error `δ ≤ 1/2`,
setting `Δ := N * (1 - ε) - T + δ * T + 2 * h_2(δ)`:
`(1 / N_A) * ∑_{i < N_A - L} (H(Y_{B, t_i} | Y, E, Y_{B, < t_i}, Y_{B, (t_i, t_{i+L}]}) / (1 - ε))
   ≥ 1 - L / N_A - (L + 1) * Δ / (N_A * (1 - ε))`. -/
theorem no_short_window_fec_exact {T N L : ℕ} {ε δ : ℝ}
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (hε1 : ε < 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (hNA_pos : 0 < (aliceSlots strat.schedule).card)
    (herr : avgTreeError strat ε hε hε1.le ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + δ * (T : ℝ) + 2 * binaryEntropy δ
    let NA := (aliceSlots strat.schedule).card
    let tOf := aliceSlotEnum strat.schedule
    1 - (L : ℝ) / (NA : ℝ) - ((L + 1 : ℕ) : ℝ) * Δ / ((NA : ℝ) * (1 - ε)) ≤
      (1 / (NA : ℝ)) * ∑ i : Fin (NA - L),
        condEntropy ((jointLaw T N ε hε hε1.le).map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε) := by
  intro Δ NA tOf
  have hε' : ε ≤ 1 := hε1.le
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hNA_R_pos : (0 : ℝ) < (NA : ℝ) := Nat.cast_pos.mpr hNA_pos
  -- Step 1: Lower bound `H(Y_B | Y, E) ≥ N_A * (1 - ε) - Δ`.
  have hHYB_ge : (NA : ℝ) * (1 - ε) - Δ ≤
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (xye.1.2, xye.2))) := by
    have hP_YE : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, xye.2))) = (T : ℝ) / 2 := by
      have hprod_eq : ((jointLaw T N ε hε hε').map fun xye =>
          ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, xye.2))) =
          (((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2)).prod
            (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)).map fun p => (p.1.1, (p.1.2, p.2)) := by
        apply probDist_eq_of_pmf'; intro ⟨tr, y, e⟩
        simp only [ProbDist.map, ProbDist.prod, jointLaw]
        rw [Fintype.sum_prod_type]
        trans (∑ xy : TreeInput T 0 × TreeInput T 1,
            (if (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y then (treeLaw T).pmf xy else 0) *
            (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e)
        · apply Finset.sum_congr rfl; intro xy _
          rw [Finset.sum_eq_single e]
          · by_cases h : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y <;> simp [h]
          · intro e' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.sum_mul]; symm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (tr, y)]
          · rw [Finset.sum_eq_single e]
            · simp only [↓reduceIte]; congr 1
              apply Finset.sum_congr rfl; intro xy _
              by_cases h : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.2 = y <;> simp [h]
            · intro e' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro p _ hne; apply Finset.sum_eq_zero; intro e' _
            have : ¬ (p.1 = tr ∧ p.2 = y ∧ e' = e) := fun ⟨h1, h2, _⟩ => hne (Prod.ext h1 h2)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod_eq, condEntropy_drop_indep]
      have htb := tree_path_entropy_given_bob T
      obtain ⟨k, rfl⟩ := hTev
      have hk : Fintype.card { t : Fin (k + k) // t.val % 2 = 0 } = k := by
        have eqv : { t : Fin (k + k) // t.val % 2 = 0 } ≃ Fin k :=
          { toFun := fun t => ⟨t.1.val / 2, by have := t.1.isLt; omega⟩
            invFun := fun i => ⟨⟨2 * i.val, by have := i.isLt; omega⟩, by change (2 * i.val) % 2 = 0; omega⟩
            left_inv := fun t => by apply Subtype.ext; apply Fin.ext; change 2 * (t.1.val / 2) = t.1.val; have := t.2; omega
            right_inv := fun i => by apply Fin.ext; change (2 * i.val) / 2 = i.val; omega }
        exact (Fintype.card_congr eqv).trans (Fintype.card_fin k)
      rw [hk] at htb; push_cast; linarith
    have hFano : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardBob strat xye, (xye.1.2, xye.2)))) ≤
        binaryEntropy δ + δ * ((T : ℝ) / 2) := by
      exact ordered_half_path_fano_bob hε hε' hTev strat id herr hδ1
    have hch1 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardBob strat xye, (xye.1.2, xye.2))))
    have hch2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, xye.2))))
    have hsw := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
      (((treeProtocol T).transcript xye.1.1 xye.1.2, heardBob strat xye), (xye.1.2, xye.2)))
      (Equiv.prodComm _ _)
    simp_rw [probDist_map_map] at hch1 hch2 hsw
    dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hch1 hch2 hsw
    have hnn := Bridge.condEntropy_nonneg ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.2, xye.2))))
    have hHYB_T2 : (T : ℝ) / 2 - binaryEntropy δ - δ * ((T : ℝ) / 2) ≤
        condEntropy ((jointLaw T N ε hε hε').map fun xye => (heardBob strat xye, (xye.1.2, xye.2))) := by
      linarith [hch1, hch2, hsw, hP_YE, hFano, hnn]
    have hNB_ge : (T : ℝ) / 2 - binaryEntropy δ - δ * ((T : ℝ) / 2) ≤
        ((bobSlots strat.schedule).card : ℝ) * (1 - ε) := by
      have hYA_le := condEntropy_heardAlice_le hε hε' strat
      have hP_XE : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) = (T : ℝ) / 2 := by
        have hprod_eq : ((jointLaw T N ε hε hε').map fun xye =>
            ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))) =
            (((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)).prod
              ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).map (erasuresOn (bobSlots strat.schedule)))).map
              fun p => (p.1.1, (p.1.2, p.2)) := by
          apply probDist_eq_of_pmf'; intro ⟨tr, x, eb⟩
          simp only [ProbDist.map, ProbDist.prod, jointLaw]
          rw [Fintype.sum_prod_type]
          trans (∑ xy : TreeInput T 0 × TreeInput T 1,
              (if (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x then (treeLaw T).pmf xy else 0) *
              ∑ e : Fin N → Bool, if erasuresOn (bobSlots strat.schedule) e = eb then (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e else 0)
          · apply Finset.sum_congr rfl; intro xy _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            by_cases h1 : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x <;>
            by_cases h2 : erasuresOn (bobSlots strat.schedule) e = eb <;> simp [h1, h2]
          · rw [← Finset.sum_mul]; symm
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (tr, x)]
            · rw [Finset.sum_eq_single eb]
              · simp only [↓reduceIte]; congr 1
                · apply Finset.sum_congr rfl; intro xy _; by_cases h : (treeProtocol T).transcript xy.1 xy.2 = tr ∧ xy.1 = x <;> simp [h]
                · apply Finset.sum_congr rfl; intro e _; by_cases h : erasuresOn (bobSlots strat.schedule) e = eb <;> simp [h]
              · intro eb' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p _ hne; apply Finset.sum_eq_zero; intro eb' _
              have : ¬ (p.1 = tr ∧ p.2 = x ∧ eb' = eb) := fun ⟨h1, h2, _⟩ => hne (Prod.ext h1 h2)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod_eq, condEntropy_drop_indep]
        have hta := tree_path_entropy_given_alice T
        obtain ⟨k, rfl⟩ := hTev
        have hk : Fintype.card { t : Fin (k + k) // t.val % 2 = 1 } = k := by
          have eqv : { t : Fin (k + k) // t.val % 2 = 1 } ≃ Fin k :=
            { toFun := fun t => ⟨t.1.val / 2, by have := t.1.isLt; omega⟩
              invFun := fun i => ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, by change (2 * i.val + 1) % 2 = 1; omega⟩
              left_inv := fun t => by apply Subtype.ext; apply Fin.ext; change 2 * (t.1.val / 2) + 1 = t.1.val; have := t.2; omega
              right_inv := fun i => by apply Fin.ext; change (2 * i.val + 1) / 2 = i.val; omega }
          exact (Fintype.card_congr eqv).trans (Fintype.card_fin k)
        rw [hk] at hta; push_cast; linarith
      have hFanoA : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))) ≤
          binaryEntropy δ + δ * ((T : ℝ) / 2) := by
        exact ordered_half_path_fano_alice hε hε' hTev strat
          (erasuresOn (bobSlots strat.schedule)) herr hδ1
      have hca1 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        ((treeProtocol T).transcript xye.1.1 xye.1.2, (heardAlice strat xye, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))))
      have hca2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))))
      have hswa := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
        (((treeProtocol T).transcript xye.1.1 xye.1.2, heardAlice strat xye), (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2)))
        (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at hca1 hca2 hswa
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hca1 hca2 hswa
      have hnna := Bridge.condEntropy_nonneg ((jointLaw T N ε hε hε').map fun xye =>
        (heardAlice strat xye, ((treeProtocol T).transcript xye.1.1 xye.1.2, (xye.1.1, erasuresOn (bobSlots strat.schedule) xye.2))))
      linarith
    have hcard_ab : (NA : ℝ) + ((bobSlots strat.schedule).card : ℝ) = (N : ℝ) := by
      have hdisj : Disjoint (aliceSlots strat.schedule) (bobSlots strat.schedule) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have ha := (Finset.mem_filter.mp h1).2
        have hb := (Finset.mem_filter.mp h2).2
        rw [ha] at hb; exact Bool.noConfusion hb
      have hunion : aliceSlots strat.schedule ∪ bobSlots strat.schedule = Finset.univ := by
        ext t; simp only [Finset.mem_union, aliceSlots, bobSlots, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases strat.schedule t <;> simp
      have hnat : (aliceSlots strat.schedule).card + (bobSlots strat.schedule).card = N := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hmul_ab : (NA : ℝ) * (1 - ε) + ((bobSlots strat.schedule).card : ℝ) * (1 - ε) = (N : ℝ) * (1 - ε) := by
      rw [← add_mul, hcard_ab]
    dsimp [Δ]; linarith only [hHYB_T2, hNB_ge, hmul_ab]
  -- Step 2: Per-slot upper bound `H(Y_{B, t_i} | Y, E, f) ≤ 1 - ε`.
  have hslot_le : ∀ {β : Type} [Fintype β] (f : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) → β)
      (i : Fin NA),
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye (tOf i), ((xye.1.2, xye.2), f xye))) ≤ 1 - ε := by
    intro β _ f i
    have htA : strat.schedule (tOf i) = false := by
      have hmem : tOf i ∈ aliceSlots strat.schedule := (aliceSlots strat.schedule).orderEmbOfFin_mem rfl i
      exact (Finset.mem_filter.mp hmem).2
    let isN : (TreeInput T 1 × (Fin N → Bool)) × β → Bool := fun c => c.1.2 (tOf i)
    refine (condEntropy_optionBool_le_prob_some _ isN ?_).trans ?_
    · intro x a ha
      simp only [ProbDist.map] at ha
      have ⟨xye, _, hxye_eq, _⟩ : ∃ xye ∈ (Finset.univ : Finset _),
          (heardBob strat xye (tOf i), ((xye.1.2, xye.2), f xye)) = (x, a) ∧
          0 < (jointLaw T N ε hε hε').pmf xye := by
        by_contra hnone; push Not at hnone
        rw [Finset.sum_eq_zero] at ha
        · exact lt_irrefl _ ha
        · intro xye hmem
          by_cases heq : (heardBob strat xye (tOf i), ((xye.1.2, xye.2), f xye)) = (x, a)
          · have := le_antisymm (hnone xye hmem heq) (ProbDist.nonneg _ _)
            simp [heq, this]
          · simp [heq]
      have hx : x = heardBob strat xye (tOf i) := (congrArg Prod.fst hxye_eq).symm
      have ha_e : a.1.2 (tOf i) = xye.2 (tOf i) := (congrArg (fun p => p.2.1.2 (tOf i)) hxye_eq).symm
      rw [hx, show isN a = xye.2 (tOf i) from ha_e]
      unfold heardBob heard
      simp only [Fin.castLE_refl, htA, Bool.false_eq_true, ↓reduceIte]
      have h1 := strat.run_castLE xye.1.1 xye.1.2 xye.2 (tOf i).isLt le_rfl (Fin.last (tOf i).val)
      have hcast : Fin.castLE (tOf i).isLt (Fin.last (tOf i).val) = tOf i := Fin.ext rfl
      rw [hcast] at h1
      have h2 := strat.run_last xye.1.1 xye.1.2 xye.2 (tOf i)
      rw [h1.trans h2]
      cases xye.2 (tOf i) <;> simp
    · rw [distExpect_map, distExpect_jointLaw_eq_maskExpect]
      have hconst : ∀ e : Fin N → Bool,
          distExpect (treeLaw T) (fun xy =>
            if isN ((xy.2, e), f (xy, e)) = true then (0 : ℝ) else 1) =
            if e (tOf i) = true then (0 : ℝ) else 1 := fun e => by
        dsimp only [isN]; exact distExpect_const (treeLaw T) (if e (tOf i) = true then (0 : ℝ) else 1)
      simp_rw [hconst]
      have h1 : (fun e : Fin N → Bool => if e (tOf i) = true then (0 : ℝ) else 1) =
          fun e => 1 - if e (tOf i) = true then (1 : ℝ) else 0 := by
        funext e; by_cases h : e (tOf i) = true <;> simp [h]
      rw [h1, maskExpect_sub, maskExpect_const, maskExpect_single_erased]
  -- Step 3: `H(Y_B | Y, E) = H(fun i : Fin NA => heardBob (tOf i) | Y, E)`.
  have hYB_eq_alice : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
      (heardBob strat xye, (xye.1.2, xye.2))) =
      condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (fun i : Fin NA => heardBob strat xye (tOf i), (xye.1.2, xye.2))) := by
    let proj : (Fin N → Option Bool) → (Fin NA → Option Bool) := fun g i => g (tOf i)
    let lift : (Fin NA → Option Bool) → (Fin N → Option Bool) := fun h t =>
      if ht : t ∈ aliceSlots strat.schedule then
        h (((aliceSlots strat.schedule).orderIsoOfFin rfl).symm ⟨t, ht⟩)
      else none
    have hcomp : ∀ xye, lift (proj (heardBob strat xye)) = heardBob strat xye := by
      intro xye; funext t
      by_cases ht : t ∈ aliceSlots strat.schedule
      · simp only [lift, proj, ht, ↓reduceDIte]
        congr 1
        have := ((aliceSlots strat.schedule).orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩
        exact congrArg Subtype.val this
      · simp only [lift, ht, ↓reduceDIte]
        have htr : strat.schedule t = true := by
          have : strat.schedule t ≠ false := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Bool.eq_true_of_not_eq_false this
        simp [heardBob, heard, htr]
    have hle1 : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (fun i : Fin NA => heardBob strat xye (tOf i), (xye.1.2, xye.2))) ≤
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye, (xye.1.2, xye.2))) := by
      have h := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (proj (heardBob strat xye), (xye.1.2, xye.2))))
      have hdet := condEntropy_det_zero ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (xye.1.2, xye.2))) (fun c => proj c.1)
      have h2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        (proj (heardBob strat xye), (heardBob strat xye, (xye.1.2, xye.2))))
      have hsw := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
        ((heardBob strat xye, proj (heardBob strat xye)), (xye.1.2, xye.2))) (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at h hdet h2 hsw
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at h hdet h2 hsw
      have hnn := Bridge.condEntropy_nonneg ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (proj (heardBob strat xye), (xye.1.2, xye.2))))
      linarith
    have hle2 : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (xye.1.2, xye.2))) ≤
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (fun i : Fin NA => heardBob strat xye (tOf i), (xye.1.2, xye.2))) := by
      have h := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        (proj (heardBob strat xye), (heardBob strat xye, (xye.1.2, xye.2))))
      have hdet := condEntropy_det_zero ((jointLaw T N ε hε hε').map fun xye =>
        (proj (heardBob strat xye), (xye.1.2, xye.2))) (fun c => lift c.1)
      have h2 := condEntropy_pair ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye, (proj (heardBob strat xye), (xye.1.2, xye.2))))
      have hsw := condEntropy_map_equiv_fst ((jointLaw T N ε hε hε').map fun xye =>
        ((proj (heardBob strat xye), heardBob strat xye), (xye.1.2, xye.2))) (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at h hdet h2 hsw
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at h hdet h2 hsw
      have hdet' : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye, (proj (heardBob strat xye), (xye.1.2, xye.2)))) = 0 := by
        rw [← hdet]; congr 2; funext xye; exact Prod.ext (hcomp xye).symm rfl
      have hnn := Bridge.condEntropy_nonneg ((jointLaw T N ε hε hε').map fun xye =>
        (proj (heardBob strat xye), (heardBob strat xye, (xye.1.2, xye.2))))
      linarith
    linarith
  -- Step 4: For each offset `j : Fin (L + 1)`, apply `fecPerm NA L hL j`!
  have hoff : ∀ j : Fin (L + 1),
      ∑ i ∈ (Finset.univ : Finset (Fin (NA - L))).filter (fun i => i.val % (L + 1) = j.val),
        ((1 - ε) - condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))) ≤ Δ := by
    intro j
    let σ : Equiv.Perm (Fin NA) := fecPerm NA L hL j
    let eqvPerm : (Fin NA → Option Bool) ≃ (Fin NA → Option Bool) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    have hperm_eq : condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (fun k : Fin NA => heardBob strat xye (tOf (σ k)), (xye.1.2, xye.2))) =
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (fun i : Fin NA => heardBob strat xye (tOf i), (xye.1.2, xye.2))) := by
      have h := condEntropy_map_equiv_fst
        ((jointLaw T N ε hε hε').map fun xye => (fun i : Fin NA => heardBob strat xye (tOf i), (xye.1.2, xye.2)))
        eqvPerm
      rw [probDist_map_map] at h; exact h
    have hchain_ge : (NA : ℝ) * (1 - ε) - Δ ≤
        ∑ k : Fin NA, condEntropy (((jointLaw T N ε hε hε').map fun xye =>
          (fun m : Fin NA => heardBob strat xye (tOf (σ m)), (xye.1.2, xye.2))).map fun zb =>
          (zb.1 k, (zb.2, fun m : Fin k.val => zb.1 ⟨m.val, lt_trans m.isLt k.isLt⟩))) := by
      rw [← condEntropy_fin_chain_rule, hperm_eq, ← hYB_eq_alice]; exact hHYB_ge
    have hterm_le : ∀ k : Fin NA,
        condEntropy (((jointLaw T N ε hε hε').map fun xye =>
          (fun m : Fin NA => heardBob strat xye (tOf (σ m)), (xye.1.2, xye.2))).map fun zb =>
          (zb.1 k, (zb.2, fun m : Fin k.val => zb.1 ⟨m.val, lt_trans m.isLt k.isLt⟩))) ≤ 1 - ε := by
      intro k; rw [probDist_map_map]
      exact hslot_le (fun xye => fun m : Fin k.val => heardBob strat xye (tOf (σ ⟨m.val, lt_trans m.isLt k.isLt⟩))) (σ k)
    let S := (Finset.univ : Finset (Fin (NA - L))).filter (fun i => i.val % (L + 1) = j.val)
    let kOf : Fin (NA - L) → Fin NA := fun i => ⟨i.val + L, by omega⟩
    have hσ_kOf : ∀ i ∈ S, σ (kOf i) = ⟨i.val, by omega⟩ := by
      intro i hi
      have hmod : i.val % (L + 1) = j.val := (Finset.mem_filter.mp hi).2
      have hdm_i := Nat.div_add_mod i.val (L + 1)
      have hij : j.val ≤ i.val := by omega
      have hsub_ij : i.val - j.val = (L + 1) * (i.val / (L + 1)) := by omega
      have hdm := Nat.div_add_mod (i.val - j.val) (L + 1)
      have hrm : (i.val - j.val) % (L + 1) = 0 := by rw [hsub_ij, Nat.mul_mod_right]
      have hqmul : (L + 1) * ((i.val - j.val) / (L + 1)) = (i.val - j.val) / (L + 1) * (L + 1) := Nat.mul_comm _ _
      have hsub : i.val + L - j.val = L + (L + 1) * ((i.val - j.val) / (L + 1)) := by omega
      have hq_eq : (i.val + L - j.val) / (L + 1) = (i.val - j.val) / (L + 1) := by
        rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      have hrem_eq : (i.val + L - j.val) % (L + 1) = L := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hb : j.val ≤ i.val + L ∧ (i.val + L - j.val) / (L + 1) * (L + 1) + j.val + L < NA :=
        ⟨by omega, by rw [hq_eq]; omega⟩
      have hb2 : (i.val - j.val) / (L + 1) * (L + 1) + j.val + L < NA := by omega
      apply Fin.ext
      dsimp only [σ, fecPerm, kOf, Equiv.coe_fn_mk]
      simp only [hb.1, hb.2, hb2, true_and, ↓reduceDIte, hq_eq, hrem_eq, lt_self_iff_false, ↓reduceIte]
      omega
    have hfiner : ∀ i ∈ S,
        condEntropy (((jointLaw T N ε hε hε').map fun xye =>
          (fun m : Fin NA => heardBob strat xye (tOf (σ m)), (xye.1.2, xye.2))).map fun zb =>
          (zb.1 (kOf i), (zb.2, fun m : Fin (kOf i).val => zb.1 ⟨m.val, lt_trans m.isLt (kOf i).isLt⟩))) ≤
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) := by
      intro i hi
      rw [probDist_map_map]
      have hmod : i.val % (L + 1) = j.val := (Finset.mem_filter.mp hi).2
      have hdm_i := Nat.div_add_mod i.val (L + 1)
      have hij : j.val ≤ i.val := by omega
      have hsub_ij : i.val - j.val = (L + 1) * (i.val / (L + 1)) := by omega
      have hdm := Nat.div_add_mod (i.val - j.val) (L + 1)
      have hrm : (i.val - j.val) % (L + 1) = 0 := by rw [hsub_ij, Nat.mul_mod_right]
      have hqmul : (L + 1) * ((i.val - j.val) / (L + 1)) = (i.val - j.val) / (L + 1) * (L + 1) := Nat.mul_comm _ _
      have hlt_map : ∀ m : Fin NA, m.val < i.val → (σ.symm m).val < i.val + L := by
        intro m hm
        dsimp only [σ, fecPerm, Equiv.coe_fn_symm_mk]
        by_cases hb : j.val ≤ m.val ∧ (m.val - j.val) / (L + 1) * (L + 1) + j.val + L < NA
        · simp only [hb.1, hb.2, true_and, ↓reduceDIte]
          have hdm_m := Nat.div_add_mod (m.val - j.val) (L + 1)
          have hqmul_m : (L + 1) * ((m.val - j.val) / (L + 1)) = (m.val - j.val) / (L + 1) * (L + 1) := Nat.mul_comm _ _
          have hrem_m : (m.val - j.val) % (L + 1) < L + 1 := Nat.mod_lt _ (by omega)
          have hq_lt : (m.val - j.val) / (L + 1) < (i.val - j.val) / (L + 1) := by
            by_contra hge; push Not at hge
            have hmul : (L + 1) * ((i.val - j.val) / (L + 1)) ≤ (L + 1) * ((m.val - j.val) / (L + 1)) :=
              Nat.mul_le_mul_left _ hge
            omega
          have hmul_le : ((m.val - j.val) / (L + 1) + 1) * (L + 1) ≤ (i.val - j.val) / (L + 1) * (L + 1) :=
            Nat.mul_le_mul_right _ hq_lt
          have hexp : ((m.val - j.val) / (L + 1) + 1) * (L + 1) = (m.val - j.val) / (L + 1) * (L + 1) + (L + 1) := by ring
          split_ifs
          · change j.val + (m.val - j.val) / (L + 1) * (L + 1) + L < i.val + L; omega
          · change j.val + (m.val - j.val) / (L + 1) * (L + 1) + ((m.val - j.val) % (L + 1) - 1) < i.val + L; omega
        · simp only [hb, ↓reduceDIte]; omega
      have hwin_map : ∀ d : Fin L, (σ.symm ⟨i.val + 1 + d.val, by omega⟩).val < i.val + L := by
        intro d
        have hsub : i.val + 1 + d.val - j.val = (d.val + 1) + (L + 1) * ((i.val - j.val) / (L + 1)) := by omega
        have hdiv : (i.val + 1 + d.val - j.val) / (L + 1) = (i.val - j.val) / (L + 1) := by
          rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by have := d.isLt; omega), zero_add]
        have hrem : (i.val + 1 + d.val - j.val) % (L + 1) = d.val + 1 := by
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := d.isLt; omega)]
        have hb : j.val ≤ i.val + 1 + d.val ∧ (i.val + 1 + d.val - j.val) / (L + 1) * (L + 1) + j.val + L < NA :=
          ⟨by omega, by rw [hdiv]; omega⟩
        have hb2 : (i.val - j.val) / (L + 1) * (L + 1) + j.val + L < NA := by omega
        dsimp only [σ, fecPerm, Equiv.coe_fn_symm_mk]
        simp only [hb.1, hb.2, hb2, true_and, ↓reduceDIte, hdiv, hrem, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have := d.isLt; omega
      let proj : (TreeInput T 1 × (Fin N → Bool)) × (Fin (kOf i).val → Option Bool) →
          (TreeInput T 1 × (Fin N → Bool)) ×
            ((Fin (tOf ⟨i.val, by omega⟩).val → Option Bool) × (Fin L → Option Bool)) := fun c =>
        (c.1,
         (fun u =>
            let t : Fin N := ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩
            if ht : t ∈ aliceSlots strat.schedule then
              let idx := ((aliceSlots strat.schedule).orderIsoOfFin rfl).symm ⟨t, ht⟩
              if hidx : idx.val < i.val then
                c.2 ⟨(σ.symm idx).val, hlt_map idx hidx⟩
              else none
            else none,
          fun d =>
            c.2 ⟨(σ.symm ⟨i.val + 1 + d.val, by omega⟩).val, hwin_map d⟩))
      have hproj_eq : ∀ xye,
          proj ((xye.1.2, xye.2), fun m : Fin (kOf i).val => heardBob strat xye (tOf (σ ⟨m.val, lt_trans m.isLt (kOf i).isLt⟩))) =
          ((xye.1.2, xye.2),
           (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
            fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))) := by
        intro xye
        apply Prod.ext; · rfl
        · apply Prod.ext
          · funext u
            dsimp only [proj]
            set t : Fin N := ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩
            by_cases ht : t ∈ aliceSlots strat.schedule
            · simp only [ht, ↓reduceDIte]
              set idx := ((aliceSlots strat.schedule).orderIsoOfFin rfl).symm ⟨t, ht⟩
              have hto : tOf idx = t := by
                have := ((aliceSlots strat.schedule).orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩
                exact congrArg Subtype.val this
              have hidx_lt : idx.val < i.val := by
                have hlt_t : tOf idx < tOf ⟨i.val, by omega⟩ := by
                  rw [hto]; exact u.isLt
                exact (tOf.lt_iff_lt).mp hlt_t
              simp only [hidx_lt, ↓reduceDIte]
              have hσs : σ ⟨(σ.symm idx).val, lt_trans (hlt_map idx hidx_lt) (kOf i).isLt⟩ = idx := by
                convert σ.apply_symm_apply idx using 2
              rw [hσs, hto]
            · simp only [ht, ↓reduceDIte]
              have htr : strat.schedule t = true := by
                have : strat.schedule t ≠ false := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                exact Bool.eq_true_of_not_eq_false this
              simp [heardBob, heard, htr]
          · funext d
            dsimp only [proj]
            have hσs : σ ⟨(σ.symm ⟨i.val + 1 + d.val, by omega⟩).val, lt_trans (hwin_map d) (kOf i).isLt⟩ =
                ⟨i.val + 1 + d.val, by omega⟩ := by
              convert σ.apply_symm_apply ⟨i.val + 1 + d.val, by omega⟩ using 2
            rw [hσs]
      have h1 := condEntropy_map_snd_le
        ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye (tOf (σ (kOf i))),
           ((xye.1.2, xye.2), fun m : Fin (kOf i).val => heardBob strat xye (tOf (σ ⟨m.val, lt_trans m.isLt (kOf i).isLt⟩)))))
        proj
      rw [probDist_map_map] at h1
      refine h1.trans (le_of_eq ?_)
      congr 2; funext xye
      dsimp only [Function.comp_def]
      exact Prod.ext (by rw [hσ_kOf i hi]) (hproj_eq xye)
    have hall_le : ∑ k : Fin NA,
        ((1 - ε) - condEntropy (((jointLaw T N ε hε hε').map fun xye =>
          (fun m : Fin NA => heardBob strat xye (tOf (σ m)), (xye.1.2, xye.2))).map fun zb =>
          (zb.1 k, (zb.2, fun m : Fin k.val => zb.1 ⟨m.val, lt_trans m.isLt k.isLt⟩)))) ≤ Δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hinj_k : Set.InjOn kOf S := fun i1 _ i2 _ h => Fin.ext (by have := Fin.mk.inj h; omega)
    have hsub_le : ∑ i ∈ S,
        ((1 - ε) - condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))) ≤
        ∑ k ∈ S.image kOf,
          ((1 - ε) - condEntropy (((jointLaw T N ε hε hε').map fun xye =>
            (fun m : Fin NA => heardBob strat xye (tOf (σ m)), (xye.1.2, xye.2))).map fun zb =>
            (zb.1 k, (zb.2, fun m : Fin k.val => zb.1 ⟨m.val, lt_trans m.isLt k.isLt⟩)))) := by
      rw [Finset.sum_image (fun i1 h1 i2 h2 h => hinj_k h1 h2 h)]
      exact Finset.sum_le_sum fun i hi => by linarith [hfiner i hi]
    exact (hsub_le.trans (Finset.sum_le_univ_sum_of_nonneg fun k => by linarith [hterm_le k])).trans hall_le
  -- Step 5: Sum `hoff` over `j : Fin (L + 1)` to cover every `i : Fin (NA - L)` once!
  have hsum_all : ∑ i : Fin (NA - L),
      ((1 - ε) - condEntropy ((jointLaw T N ε hε hε').map fun xye =>
        (heardBob strat xye (tOf ⟨i.val, by omega⟩),
         ((xye.1.2, xye.2),
          (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
            heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
           fun d : Fin L =>
            heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))) ≤
      ((L + 1 : ℕ) : ℝ) * Δ := by
    have hpart : ∑ j : Fin (L + 1),
        ∑ i ∈ (Finset.univ : Finset (Fin (NA - L))).filter (fun i => i.val % (L + 1) = j.val),
          ((1 - ε) - condEntropy ((jointLaw T N ε hε hε').map fun xye =>
            (heardBob strat xye (tOf ⟨i.val, by omega⟩),
             ((xye.1.2, xye.2),
              (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
               fun d : Fin L =>
                heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))) =
        ∑ i : Fin (NA - L),
          ((1 - ε) - condEntropy ((jointLaw T N ε hε hε').map fun xye =>
            (heardBob strat xye (tOf ⟨i.val, by omega⟩),
             ((xye.1.2, xye.2),
              (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
               fun d : Fin L =>
                heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨⟨i.val % (L + 1), Nat.mod_lt _ (by omega)⟩, rfl⟩
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [← hpart]
    calc ∑ j : Fin (L + 1), _ ≤ ∑ _j : Fin (L + 1), Δ := Finset.sum_le_sum fun j _ => hoff j
      _ = ((L + 1 : ℕ) : ℝ) * Δ := by simp [nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
  have hcast_sub : (NA : ℝ) - (L : ℝ) ≤ ((NA - L : ℕ) : ℝ) := by
    by_cases h : L ≤ NA
    · rw [Nat.cast_sub h]
    · have : NA - L = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [this, Nat.cast_zero]
      have : (NA : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_not_ge h
      linarith
  have h1 : ((NA : ℝ) - (L : ℝ)) * (1 - ε) - ((L + 1 : ℕ) : ℝ) * Δ ≤
      ∑ i : Fin (NA - L),
        condEntropy ((jointLaw T N ε hε hε').map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) := by
    nlinarith only [hcast_sub, h1mε_pos, hsum_all]
  have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hNA_R_pos h1mε_pos).le
  refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
  · field_simp [hNA_R_pos.ne', h1mε_pos.ne']
  · rw [← Finset.sum_div]; field_simp [hNA_R_pos.ne', h1mε_pos.ne']

/-- The same short-window lower bound with the relaxed slack used downstream. -/
theorem no_short_window_fec {T N L : ℕ} {ε δ : ℝ}
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (hε1 : ε < 1) (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (hNA_pos : 0 < (aliceSlots strat.schedule).card)
    (herr : avgTreeError strat ε hε hε1.le ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
    let NA := (aliceSlots strat.schedule).card
    let tOf := aliceSlotEnum strat.schedule
    1 - (L : ℝ) / (NA : ℝ) - ((L + 1 : ℕ) : ℝ) * Δ / ((NA : ℝ) * (1 - ε)) ≤
      (1 / (NA : ℝ)) * ∑ i : Fin (NA - L),
        condEntropy ((jointLaw T N ε hε hε1.le).map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε) := by
  intro Δ NA tOf
  have hnonneg : 0 ≤ avgTreeError strat ε hε hε1.le :=
    (distExpect_const _ 0).symm.le.trans <|
      distExpect_mono _ fun _ => by split_ifs <;> norm_num
  have hδ0 := hnonneg.trans herr
  have hΔ : (N : ℝ) * (1 - ε) - (T : ℝ) + δ * (T : ℝ) + 2 * binaryEntropy δ ≤ Δ := by
    have hmul := mul_nonneg hδ0 (Nat.cast_nonneg (α := ℝ) T)
    dsimp [Δ]
    linarith
  have hden : 0 ≤ (NA : ℝ) * (1 - ε) := mul_nonneg (Nat.cast_nonneg NA) (sub_nonneg.mpr hε1.le)
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α := ℝ) (L + 1))) hden
  refine le_trans (sub_le_sub_left hm _) ?_
  exact no_short_window_fec_exact hL hε hε1 hTev strat hNA_pos herr hδ1


end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
