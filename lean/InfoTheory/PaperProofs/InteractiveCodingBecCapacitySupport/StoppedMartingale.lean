import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.FiniteInfo

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Prefix of a binary tuple of length `k ≤ n`. -/
def bitPrefix {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) : Fin k → Bool :=
  fun i => b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Stopped binary prefix of length `K b ≤ n`, represented as a sigma type. -/
abbrev StoppedPrefix (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → Bool

def stoppedPrefixOf {n : ℕ} (K : (Fin n → Bool) → Fin (n + 1)) (b : Fin n → Bool) :
    StoppedPrefix n :=
  ⟨K b, bitPrefix b (K b).val (Nat.le_of_lt_succ (K b).isLt)⟩

/-- `K` is a stopping time with respect to the prefix filtration `σ(B_1, ..., B_j)`. -/
def IsPrefixStoppingTime {n : ℕ} (K : (Fin n → Bool) → Fin (n + 1)) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ n) (b b' : Fin n → Bool),
    bitPrefix b j hj = bitPrefix b' j hj → (j < (K b).val ↔ j < (K b').val)

/-- Conditional probability `P(B_j = v | B_{<j} = pref)` for a law on `Fin n → Bool`. -/
noncomputable def condBitProb {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) (v : Bool) : ℝ :=
  let num := ∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref ∧ b j = v then P.pmf b else 0
  let den := ∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref then P.pmf b else 0
  if 0 < den then num / den else 1 / 2

theorem condBitProb_nonneg {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) (v : Bool) : 0 ≤ condBitProb P j pref v := by
  unfold condBitProb
  dsimp only
  split_ifs with h
  · exact div_nonneg (Finset.sum_nonneg fun b _ => by split_ifs; exact P.nonneg b; exact le_rfl) h.le
  · norm_num

theorem condBitProb_add {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) :
    condBitProb P j pref true + condBitProb P j pref false = 1 := by
  unfold condBitProb
  dsimp only
  split_ifs with h
  · rw [← add_div, ← Finset.sum_add_distrib]
    have hsum : (∑ b : Fin n → Bool,
        ((if bitPrefix b j.val j.isLt.le = pref ∧ b j = true then P.pmf b else 0) +
         (if bitPrefix b j.val j.isLt.le = pref ∧ b j = false then P.pmf b else 0))) =
        ∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref then P.pmf b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      cases hb : b j <;> by_cases hp : bitPrefix b j.val j.isLt.le = pref <;> simp [hb, hp]
    rw [hsum, div_self h.ne']
  · norm_num

/-- Minority probability `Q_j(pref) = min(P(B_j = true | pref), P(B_j = false | pref))`. -/
noncomputable def condBitMinProb {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) : ℝ :=
  min (condBitProb P j pref true) (condBitProb P j pref false)

theorem condBitMinProb_nonneg {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) : 0 ≤ condBitMinProb P j pref :=
  le_min (condBitProb_nonneg P j pref true) (condBitProb_nonneg P j pref false)

theorem condBitMinProb_le_half {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) : condBitMinProb P j pref ≤ 1 / 2 := by
  have h := condBitProb_add P j pref
  unfold condBitMinProb
  rcases le_total (condBitProb P j pref true) (condBitProb P j pref false) with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

/-- Local MAP bit `bhat_j(pref) = argmax_v P(B_j = v | pref)`. -/
noncomputable def localMapBit {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) : Bool :=
  decide (condBitProb P j pref false ≤ condBitProb P j pref true)

theorem condBitProb_ne_localMap {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n)
    (pref : Fin j.val → Bool) :
    condBitProb P j pref (!(localMapBit P j pref)) = condBitMinProb P j pref := by
  unfold localMapBit condBitMinProb
  by_cases h : condBitProb P j pref false ≤ condBitProb P j pref true
  · simp [h, min_eq_right h]
  · simp [h, min_eq_left (le_of_not_ge h)]

/-- Greedy MAP sequence `b^* : Fin n → Bool` constructed sequentially. -/
noncomputable def greedyMapPrefix {n : ℕ} (P : ProbDist (Fin n → Bool)) :
    (k : ℕ) → k ≤ n → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := greedyMapPrefix P k (Nat.le_of_succ_le hk)
    Fin.lastCases (localMapBit P ⟨k, hk⟩ prev) prev

noncomputable def greedyMapSeq {n : ℕ} (P : ProbDist (Fin n → Bool)) : Fin n → Bool :=
  greedyMapPrefix P n le_rfl

private theorem greedyMapPrefix_castLE {n k m : ℕ} (P : ProbDist (Fin n → Bool))
    (hkm : k ≤ m) (hm : m ≤ n) (i : Fin k) :
    greedyMapPrefix P m hm (Fin.castLE hkm i) = greedyMapPrefix P k (hkm.trans hm) i := by
  induction m with
  | zero => exact Fin.elim0 (Fin.castLE hkm i)
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [greedyMapPrefix]
      exact (Fin.lastCases_castSucc (Fin.castLE (Nat.le_of_lt_succ hlt) i)).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hm))

theorem bitPrefix_greedyMapSeq {n : ℕ} (P : ProbDist (Fin n → Bool)) (k : ℕ) (hk : k ≤ n) :
    bitPrefix (greedyMapSeq P) k hk = greedyMapPrefix P k hk := by
  funext i
  exact greedyMapPrefix_castLE P hk le_rfl i

theorem greedyMapSeq_at {n : ℕ} (P : ProbDist (Fin n → Bool)) (j : Fin n) :
    greedyMapSeq P j = localMapBit P j (bitPrefix (greedyMapSeq P) j.val j.isLt.le) := by
  have h := greedyMapPrefix_castLE P j.isLt le_rfl (Fin.last j.val)
  change greedyMapSeq P j = greedyMapPrefix P (j.val + 1) j.isLt (Fin.last j.val) at h
  rw [h, greedyMapPrefix]
  simp only [Fin.lastCases_last, bitPrefix_greedyMapSeq]

/-- Cumulative minority-probability sum `S(b) = ∑_{j < K(b)} Q_j(b_{<j})`. -/
noncomputable def stoppedMinoritySum {n : ℕ} (P : ProbDist (Fin n → Bool))
    (K : (Fin n → Bool) → Fin (n + 1)) (b : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, if j.val < (K b).val then condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0

private theorem probDist_eq_of_pmf' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-- **Lemma 8 (`lem:martingale`, Part 1):** `I(B_stopped; Z) ≤ h_2(p) + p`. -/
theorem stopped_prefix_mutualInfo_le {n : ℕ}
    (J : ProbDist ((Fin n → Bool) × Bool))
    (K : (Fin n → Bool) → Fin (n + 1)) :
    let P := J.fst
    let B := stoppedPrefixOf K
    let bstar := B (greedyMapSeq P)
    let p := distProb P (fun b => B b ≠ bstar)
    mutualInfo (J.map (fun bz => (B bz.1, bz.2))) ≤ binaryEntropy p + p := by
  intro P B bstar p
  let F : StoppedPrefix n → Bool := fun s => decide (s ≠ bstar)
  let JBZ := J.map (fun bz => (B bz.1, bz.2))
  let JZB := JBZ.map Prod.swap
  let JZF := J.map (fun bz => (bz.2, F (B bz.1)))
  have hJZB_pmf (z : Bool) (s : StoppedPrefix n) :
      JZB.pmf (z, s) = ∑ bz : (Fin n → Bool) × Bool, if B bz.1 = s ∧ bz.2 = z then J.pmf bz else 0 := by
    simp only [JZB, JBZ, ProbDist.map, Prod.swap]
    rw [Finset.sum_eq_single (s, z)]
    · simp only [↓reduceIte, Prod.mk.injEq]
    · intro x _ hx
      have hne : ¬ (x.2, x.1) = (z, s) := fun h => hx (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      simp [hne]
    · simp
  have hfst : JZB.fst = JZF.fst := by
    apply probDist_eq_of_pmf'
    intro z
    unfold ProbDist.fst
    simp_rw [hJZB_pmf]
    rw [Finset.sum_comm]
    have h1 : ∀ bz : (Fin n → Bool) × Bool,
        (∑ s : StoppedPrefix n, if B bz.1 = s ∧ bz.2 = z then J.pmf bz else 0) =
          if bz.2 = z then J.pmf bz else 0 := by
      intro bz
      rw [Finset.sum_eq_single (B bz.1)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · simp
    simp_rw [h1]
    simp only [JZF, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bz _ => ?_
    rw [Finset.sum_eq_single (F (B bz.1))]
    · simp
    · intro f _ hf; simp [hf.symm]
    · simp
  have hmi_eq : mutualInfo JBZ = shannonEntropy JZF.fst - condEntropy JZB := by
    rw [← Bridge.mutualInfo_swap JBZ]
    unfold mutualInfo condEntropy
    have h1 : shannonEntropy JZB.fst + shannonEntropy JZB.snd - shannonEntropy JZB =
        shannonEntropy JZB.fst - (shannonEntropy JZB - shannonEntropy JZB.snd) := by ring
    rw [h1, hfst]
  have hJZF_false (z : Bool) : JZF.pmf (z, false) = JZB.pmf (z, bstar) := by
    rw [hJZB_pmf]
    simp only [JZF, ProbDist.map, F, Prod.mk.injEq, decide_eq_false_iff_not, not_not]
    apply Finset.sum_congr rfl; intro bz _
    by_cases h1 : bz.2 = z <;> by_cases h2 : B bz.1 = bstar <;> simp [h1, h2]
  have hJZF_snd_false : JZF.snd.pmf false = JZB.snd.pmf bstar := by
    change (∑ z : Bool, JZF.pmf (z, false)) = ∑ z : Bool, JZB.pmf (z, bstar)
    exact Finset.sum_congr rfl fun z _ => hJZF_false z
  have hJZF_snd_true : JZF.snd.pmf true = p := by
    unfold p distProb distExpect ProbDist.snd JZF ProbDist.map F P ProbDist.fst
    simp only [Prod.mk.injEq, decide_eq_true_eq]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.sum_eq_single z]
    · by_cases h : B b ≠ bstar <;> simp [h]
    · intro z' _ hz'; simp [hz'.symm]
    · simp
  have hcond_eq : condDist JZF false = condDist JZB bstar := by
    by_cases hpos : 0 < JZB.snd.pmf bstar
    · have hpos' : 0 < JZF.snd.pmf false := hJZF_snd_false ▸ hpos
      apply probDist_eq_of_pmf'
      intro z
      rw [condDist_pmf JZF hpos' z, condDist_pmf JZB hpos z, hJZF_false, hJZF_snd_false]
    · have hpos' : ¬ 0 < JZF.snd.pmf false := hJZF_snd_false ▸ hpos
      simp [condDist, hpos, hpos']
  -- Step 3: `condEntropy JZB ≥ JZF.snd.pmf false * shannonEntropy (condDist JZF false)`
  have hcond_ge : JZF.snd.pmf false * shannonEntropy (condDist JZF false) ≤ condEntropy JZB := by
    rw [condEntropy_eq_expect, hJZF_snd_false, hcond_eq]
    unfold distExpect
    exact Finset.single_le_sum
      (fun s _ => mul_nonneg (JZB.snd.nonneg s) (Bridge.shannonEntropy_nonneg _))
      (Finset.mem_univ bstar)
  -- Step 4: `condEntropy JZF = JZF.snd.pmf true * H(Z|F=true) + JZF.snd.pmf false * H(Z|F=false)`
  have hJZF_cond : condEntropy JZF =
      JZF.snd.pmf true * shannonEntropy (condDist JZF true) +
      JZF.snd.pmf false * shannonEntropy (condDist JZF false) := by
    rw [condEntropy_eq_expect]
    unfold distExpect
    exact Fintype.sum_bool _
  -- Step 5: `shannonEntropy JZF.fst - condEntropy JZF = mutualInfo JZF ≤ shannonEntropy JZF.snd = binaryEntropy p`
  have hmi_JZF : shannonEntropy JZF.fst - condEntropy JZF ≤ binaryEntropy p := by
    have hmi : mutualInfo JZF = shannonEntropy JZF.fst - condEntropy JZF := by
      unfold mutualInfo condEntropy; ring
    have hle : mutualInfo JZF ≤ shannonEntropy JZF.snd := by
      have hsw := Bridge.mutualInfo_swap JZF
      have hce : 0 ≤ condEntropy (JZF.map Prod.swap) := Bridge.condEntropy_nonneg _
      have hfst' : (JZF.map Prod.swap).fst = JZF.snd := Bridge.fst_map_swap JZF
      have hmi' : mutualInfo (JZF.map Prod.swap) =
          shannonEntropy (JZF.map Prod.swap).fst - condEntropy (JZF.map Prod.swap) := by
        unfold mutualInfo condEntropy; ring
      rw [← hsw, hmi', hfst']
      linarith
    rw [← hmi]
    calc mutualInfo JZF ≤ shannonEntropy JZF.snd := hle
      _ = binaryEntropy (JZF.snd.pmf true) := shannonEntropy_bool JZF.snd
      _ = binaryEntropy p := by rw [hJZF_snd_true]
  -- Step 6: `shannonEntropy (condDist JZF true) ≤ 1`
  have hH_le_one : shannonEntropy (condDist JZF true) ≤ 1 := by
    rw [shannonEntropy_bool]
    exact binaryEntropy_le_one ((condDist JZF true).nonneg true) (by
      have hsum : (condDist JZF true).pmf true + (condDist JZF true).pmf false = 1 := by
        simpa [Fintype.sum_bool] using (condDist JZF true).sum_one
      linarith [(condDist JZF true).nonneg false])
  have hp_nonneg : 0 ≤ p := distProb_nonneg P _
  rw [hmi_eq]
  nlinarith [hcond_ge, hJZF_cond, hmi_JZF, hH_le_one, hJZF_snd_true, hp_nonneg]

/-- **Lemma 8 (`lem:martingale`, Part 2):** `E[min(S(B), 1)] ≥ (2 / 5) * p`. -/
theorem stopped_prefix_minority_sum_ge {n : ℕ}
    (P : ProbDist (Fin n → Bool))
    (K : (Fin n → Bool) → Fin (n + 1))
    (hK : IsPrefixStoppingTime K) :
    let B := stoppedPrefixOf K
    let bstar := B (greedyMapSeq P)
    let p := distProb P (fun b => B b ≠ bstar)
    (2 / 5 : ℝ) * p ≤ distExpect P (fun b => min (stoppedMinoritySum P K b) 1) := by
  intro B bstar p
  -- Partial sums `M_k` and `S_k` for `k ≤ n`
  let M_part (b : Fin n → Bool) (k : ℕ) : ℝ :=
    ∑ j : Fin n, if j.val < k ∧ j.val < (K b).val ∧
        b j ≠ localMapBit P j (bitPrefix b j.val j.isLt.le) then 1 else 0
  let S_part (b : Fin n → Bool) (k : ℕ) : ℝ :=
    ∑ j : Fin n, if j.val < k ∧ j.val < (K b).val then
      condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0
  -- Stopping indicator `active b j`: `j < K b` AND `M_part b j = 0` AND `S_part b j < 1`
  let active (b : Fin n → Bool) (j : Fin n) : Prop :=
    j.val < (K b).val ∧ M_part b j.val = 0 ∧ S_part b j.val < 1
  -- Key measurability: `active b j` depends only on `bitPrefix b j.val j.isLt.le`!
  have hactive_pref : ∀ (j : Fin n) (b b' : Fin n → Bool),
      bitPrefix b j.val j.isLt.le = bitPrefix b' j.val j.isLt.le →
      (active b j ↔ active b' j) := by
    intro j b b' hpref
    have hKeq : j.val < (K b).val ↔ j.val < (K b').val := hK j.val j.isLt.le b b' hpref
    have hpref_le : ∀ (i : Fin n), i.val < j.val →
        bitPrefix b i.val i.isLt.le = bitPrefix b' i.val i.isLt.le := by
      intro i hi
      funext r
      have hr := congrFun hpref ⟨r.val, lt_trans r.isLt hi⟩
      exact hr
    have hbi_eq : ∀ (i : Fin n), i.val < j.val → b i = b' i := by
      intro i hi
      exact congrFun hpref ⟨i.val, hi⟩
    have hKlt : ∀ (i : Fin n), i.val < j.val → (i.val < (K b).val ↔ i.val < (K b').val) := by
      intro i hi
      exact hK i.val i.isLt.le b b' (hpref_le i hi)
    have hMeq : M_part b j.val = M_part b' j.val := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < j.val
      · simp [hi, hKlt i hi, hbi_eq i hi, hpref_le i hi]
      · simp [hi]
    have hSeq : S_part b j.val = S_part b' j.val := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < j.val
      · simp [hi, hKlt i hi, hpref_le i hi]
      · simp [hi]
    simp [active, hKeq, hMeq, hSeq]
  -- Martingale identity: `E[∑ j, 1_{active j} * 1_{b j ≠ localMap}] = E[∑ j, 1_{active j} * Q_j]`
  let M_stop (b : Fin n → Bool) : ℝ :=
    ∑ j : Fin n, if active b j ∧ b j ≠ localMapBit P j (bitPrefix b j.val j.isLt.le) then 1 else 0
  let S_stop (b : Fin n → Bool) : ℝ :=
    ∑ j : Fin n, if active b j then condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0
  have hmart : distExpect P M_stop = distExpect P S_stop := by
    simp only [M_stop, S_stop, distExpect_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    -- Partition `Fin n → Bool` by `pref := bitPrefix b j.val j.isLt.le`
    have hpart (f : (Fin n → Bool) → ℝ) :
        distExpect P f = ∑ pref : Fin j.val → Bool,
          ∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref then P.pmf b * f b else 0 := by
      unfold distExpect
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single (bitPrefix b j.val j.isLt.le)]
      · simp
      · intro pref _ hne; simp [hne.symm]
      · simp
    rw [hpart, hpart]
    apply Finset.sum_congr rfl
    intro pref _
    by_cases hact : ∃ b₀ : Fin n → Bool, bitPrefix b₀ j.val j.isLt.le = pref ∧ active b₀ j
    · obtain ⟨b₀, hb₀p, hb₀a⟩ := hact
      have hall : ∀ b : Fin n → Bool, bitPrefix b j.val j.isLt.le = pref → active b j := by
        intro b hbp
        exact (hactive_pref j b b₀ (hbp.trans hb₀p.symm)).mpr hb₀a
      -- LHS = `∑_{pref(b)=pref, b_j ≠ localMap} P(b)`
      -- RHS = `condBitMinProb P j pref * ∑_{pref(b)=pref} P(b)`
      have hlhs : (∑ b : Fin n → Bool,
          if bitPrefix b j.val j.isLt.le = pref then
            P.pmf b * (if active b j ∧ b j ≠ localMapBit P j (bitPrefix b j.val j.isLt.le) then 1 else 0)
          else 0) =
          ∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref ∧ b j = !(localMapBit P j pref) then
            P.pmf b else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hbp : bitPrefix b j.val j.isLt.le = pref
        · have ha := hall b hbp
          have hne_iff : (b j ≠ localMapBit P j pref) ↔ b j = !(localMapBit P j pref) := by
            cases b j <;> cases localMapBit P j pref <;> simp
          simp [hbp, ha, hne_iff]
        · simp [hbp]
      have hrhs : (∑ b : Fin n → Bool,
          if bitPrefix b j.val j.isLt.le = pref then
            P.pmf b * (if active b j then condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0)
          else 0) =
          (∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref then P.pmf b else 0) *
            condBitMinProb P j pref := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hbp : bitPrefix b j.val j.isLt.le = pref
        · simp [hbp, hall b hbp]
        · simp [hbp]
      rw [hlhs, hrhs, ← condBitProb_ne_localMap P j pref]
      unfold condBitProb
      dsimp only
      split_ifs with hden
      · field_simp [hden.ne']
      · have hden0 : (∑ b : Fin n → Bool, if bitPrefix b j.val j.isLt.le = pref then P.pmf b else 0) = 0 :=
          le_antisymm (not_lt.mp hden) (Finset.sum_nonneg fun b _ => by split_ifs; exact P.nonneg b; exact le_rfl)
        rw [hden0, zero_mul]
        apply Finset.sum_eq_zero
        intro b _
        split_ifs with h
        · have hle : P.pmf b ≤ ∑ b' : Fin n → Bool, if bitPrefix b' j.val j.isLt.le = pref then P.pmf b' else 0 := by
            calc P.pmf b = (if bitPrefix b j.val j.isLt.le = pref then P.pmf b else 0) := by simp [h.1]
              _ ≤ ∑ b' : Fin n → Bool, if bitPrefix b' j.val j.isLt.le = pref then P.pmf b' else 0 :=
                Finset.single_le_sum (f := fun b' : Fin n → Bool => if bitPrefix b' j.val j.isLt.le = pref then P.pmf b' else 0)
                  (fun b' _ => by split_ifs; exact P.nonneg b'; exact le_rfl) (Finset.mem_univ b)
          exact le_antisymm (hle.trans_eq hden0) (P.nonneg b)
        · rfl
    · push_neg at hact
      have h0 : ∀ b : Fin n → Bool, bitPrefix b j.val j.isLt.le = pref → ¬ active b j := hact
      have hl : (∑ b : Fin n → Bool,
          if bitPrefix b j.val j.isLt.le = pref then
            P.pmf b * (if active b j ∧ b j ≠ localMapBit P j (bitPrefix b j.val j.isLt.le) then 1 else 0)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        by_cases hbp : bitPrefix b j.val j.isLt.le = pref
        · simp [hbp, h0 b hbp]
        · simp [hbp]
      have hr : (∑ b : Fin n → Bool,
          if bitPrefix b j.val j.isLt.le = pref then
            P.pmf b * (if active b j then condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        by_cases hbp : bitPrefix b j.val j.isLt.le = pref
        · simp [hbp, h0 b hbp]
        · simp [hbp]
      rw [hl, hr]
  -- Pointwise bound 1: `S_stop b ≤ (3 / 2) * min (stoppedMinoritySum P K b) 1`
  have hS_le : ∀ b : Fin n → Bool, S_stop b ≤ (3 / 2 : ℝ) * min (stoppedMinoritySum P K b) 1 := by
    intro b
    by_cases hge1 : 1 ≤ stoppedMinoritySum P K b
    · rw [min_eq_right hge1, mul_one]
      -- Find the largest `j` with `active b j`, if any
      by_cases hex : ∃ j : Fin n, active b j
      · let s := Finset.univ.filter (fun j : Fin n => active b j)
        have hsne : s.Nonempty := by
          obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let jmax := s.max' hsne
        have hjmax_act : active b jmax := (Finset.mem_filter.mp (Finset.max'_mem s hsne)).2
        have hle_split : S_stop b ≤ S_part b jmax.val + condBitMinProb P jmax (bitPrefix b jmax.val jmax.isLt.le) := by
          unfold S_stop S_part
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jmax)]
          have hjterm : (if active b jmax then condBitMinProb P jmax (bitPrefix b jmax.val jmax.isLt.le) else 0) =
              condBitMinProb P jmax (bitPrefix b jmax.val jmax.isLt.le) := by simp [hjmax_act]
          rw [hjterm, add_comm]
          gcongr
          calc ∑ j ∈ Finset.univ.erase jmax,
                (if active b j then condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0)
              ≤ ∑ j ∈ Finset.univ.erase jmax,
                (if j.val < jmax.val ∧ j.val < (K b).val then
                  condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0) := by
                apply Finset.sum_le_sum
                intro j hj
                by_cases ha : active b j
                · have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha⟩
                  have hle : j ≤ jmax := Finset.le_max' s j hmem
                  have hne : j ≠ jmax := (Finset.mem_erase.mp hj).1
                  have hlt : j.val < jmax.val := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
                  simp [ha, hlt, ha.1]
                · simp only [ha, ↓reduceIte]
                  split_ifs
                  · exact condBitMinProb_nonneg P j _
                  · exact le_rfl
            _ ≤ ∑ j : Fin n, (if j.val < jmax.val ∧ j.val < (K b).val then
                  condBitMinProb P j (bitPrefix b j.val j.isLt.le) else 0) :=
                Finset.sum_le_univ_sum_of_nonneg fun j => by
                  split_ifs; exact condBitMinProb_nonneg P j _; exact le_rfl
        linarith [hle_split, hjmax_act.2.2, condBitMinProb_le_half P jmax (bitPrefix b jmax.val jmax.isLt.le)]
      · push_neg at hex
        have h0 : S_stop b = 0 := Finset.sum_eq_zero fun j _ => by simp [hex j]
        linarith
    · push_neg at hge1
      rw [min_eq_left hge1.le]
      have hle : S_stop b ≤ stoppedMinoritySum P K b := by
        apply Finset.sum_le_sum
        intro j _
        by_cases ha : active b j
        · simp [ha, ha.1]
        · simp only [ha, ↓reduceIte]
          split_ifs
          · exact condBitMinProb_nonneg P j _
          · exact le_rfl
      have hnn : 0 ≤ stoppedMinoritySum P K b :=
        Finset.sum_nonneg fun j _ => by split_ifs; exact condBitMinProb_nonneg P j _; exact le_rfl
      linarith
  -- Pointwise bound 2: if `B b ≠ bstar` and `stoppedMinoritySum P K b < 1`, then `1 ≤ M_stop b`
  have hM_ge : ∀ b : Fin n → Bool, B b ≠ bstar → stoppedMinoritySum P K b < 1 → 1 ≤ M_stop b := by
    intro b hne hSlt
    -- There must exist a first index `j < K b` where `b j ≠ greedyMapSeq P j`!
    have hex_diff : ∃ j : Fin n, j.val < (K b).val ∧ b j ≠ greedyMapSeq P j := by
      by_contra hall
      push_neg at hall
      -- Then `bitPrefix b (K b).val _ = bitPrefix (greedyMapSeq P) (K b).val _`
      have hpref_eq : bitPrefix b (K b).val (Nat.le_of_lt_succ (K b).isLt) =
          bitPrefix (greedyMapSeq P) (K b).val (Nat.le_of_lt_succ (K b).isLt) := by
        funext i
        exact hall ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ (K b).isLt)⟩ i.isLt
      -- Show `K b = K (greedyMapSeq P)` using `IsPrefixStoppingTime K`
      have hKeq : K b = K (greedyMapSeq P) := by
        apply Fin.ext
        by_contra hKne
        rcases lt_or_gt_of_ne hKne with hlt | hgt
        · have h1 := (hK (K b).val (Nat.le_of_lt_succ (K b).isLt) b (greedyMapSeq P) hpref_eq).mpr hlt
          omega
        · have hpref_sub : bitPrefix b (K (greedyMapSeq P)).val (Nat.le_of_lt_succ (K (greedyMapSeq P)).isLt) =
              bitPrefix (greedyMapSeq P) (K (greedyMapSeq P)).val (Nat.le_of_lt_succ (K (greedyMapSeq P)).isLt) := by
            funext i
            exact hall ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ (K (greedyMapSeq P)).isLt)⟩
              (lt_trans i.isLt hgt)
          have h1 := (hK (K (greedyMapSeq P)).val (Nat.le_of_lt_succ (K (greedyMapSeq P)).isLt)
            b (greedyMapSeq P) hpref_sub).mp hgt
          omega
      apply hne
      unfold B bstar stoppedPrefixOf
      have hheq : ∀ (k₁ k₂ : Fin (n + 1)) (hk : k₁ = k₂)
          (f₁ : Fin k₁.val → Bool) (f₂ : Fin k₂.val → Bool),
          (∀ i : Fin k₁.val, f₁ i = f₂ ⟨i.val, hk ▸ i.isLt⟩) →
          (⟨k₁, f₁⟩ : StoppedPrefix n) = ⟨k₂, f₂⟩ := by
        rintro k₁ _ rfl f₁ f₂ h
        exact Sigma.ext rfl (heq_of_eq (funext h))
      exact hheq (K b) (K (greedyMapSeq P)) hKeq _ _ (fun i => congrFun hpref_eq i)
    -- Take the minimum `j` where `j.val < (K b).val ∧ b j ≠ greedyMapSeq P j`
    let diffs := Finset.univ.filter (fun j : Fin n => j.val < (K b).val ∧ b j ≠ greedyMapSeq P j)
    have hdne : diffs.Nonempty := by
      obtain ⟨j, hj⟩ := hex_diff; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := diffs.min' hdne
    have hj₀ : j₀.val < (K b).val ∧ b j₀ ≠ greedyMapSeq P j₀ :=
      (Finset.mem_filter.mp (Finset.min'_mem diffs hdne)).2
    have hagree_lt : ∀ i : Fin n, i.val < j₀.val → b i = greedyMapSeq P i := by
      intro i hi
      by_contra hdi
      have hmem : i ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans hi hj₀.1, hdi⟩
      have hle : j₀ ≤ i := Finset.min'_le diffs i hmem
      omega
    have hpref₀ : bitPrefix b j₀.val j₀.isLt.le = bitPrefix (greedyMapSeq P) j₀.val j₀.isLt.le := by
      funext r; exact hagree_lt ⟨r.val, lt_of_lt_of_le r.isLt j₀.isLt.le⟩ r.isLt
    have hM0 : M_part b j₀.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with h
      · exfalso
        have hpref_i : bitPrefix b i.val i.isLt.le = bitPrefix (greedyMapSeq P) i.val i.isLt.le := by
          funext r; exact hagree_lt ⟨r.val, lt_of_lt_of_le r.isLt i.isLt.le⟩ (lt_trans r.isLt h.1)
        have hbi : b i = greedyMapSeq P i := hagree_lt i h.1
        rw [hbi, hpref_i, greedyMapSeq_at] at h
        exact h.2.2 rfl
      · rfl
    have hS0 : S_part b j₀.val < 1 := by
      have hle : S_part b j₀.val ≤ stoppedMinoritySum P K b := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact condBitMinProb_nonneg P i _
        · exact le_rfl
      linarith
    have hact₀ : active b j₀ := ⟨hj₀.1, hM0, hS0⟩
    have hne₀ : b j₀ ≠ localMapBit P j₀ (bitPrefix b j₀.val j₀.isLt.le) := by
      rw [hpref₀, ← greedyMapSeq_at]
      exact hj₀.2
    calc (1 : ℝ) = (if active b j₀ ∧ b j₀ ≠ localMapBit P j₀ (bitPrefix b j₀.val j₀.isLt.le) then 1 else 0) := by
          simp [hact₀, hne₀]
      _ ≤ M_stop b := by
          unfold M_stop
          exact Finset.single_le_sum
            (f := fun j : Fin n => if active b j ∧ b j ≠ localMapBit P j (bitPrefix b j.val j.isLt.le) then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
  -- Now combine `p₁ := P(S(B) ≥ 1)` and `E[M_stop] = E[S_stop]`
  let p₁ := distProb P (fun b => 1 ≤ stoppedMinoritySum P K b)
  have hb1 : p₁ ≤ distExpect P (fun b => min (stoppedMinoritySum P K b) 1) := by
    unfold p₁ distProb
    apply distExpect_mono
    intro b
    split_ifs with h
    · rw [min_eq_right h]
    · exact le_min (Finset.sum_nonneg fun j _ => by split_ifs; exact condBitMinProb_nonneg P j _; exact le_rfl)
        zero_le_one
  have hb2 : p - p₁ ≤ distExpect P M_stop := by
    unfold p p₁ distProb
    rw [← distExpect_sub]
    apply distExpect_mono
    intro b
    by_cases h1 : 1 ≤ stoppedMinoritySum P K b
    · have hMnn : 0 ≤ M_stop b := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
      split_ifs <;> linarith
    · push_neg at h1
      by_cases hne : B b ≠ bstar
      · rw [ite_eq_left hne, ite_eq_right (not_le.mpr h1), sub_zero]
        exact hM_ge b hne h1
      · have hMnn : 0 ≤ M_stop b := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        rw [ite_eq_right hne, ite_eq_right (not_le.mpr h1), sub_zero]
        exact hMnn
  have hb3 : distExpect P S_stop ≤ (3 / 2 : ℝ) * distExpect P (fun b => min (stoppedMinoritySum P K b) 1) := by
    rw [← distExpect_const_mul]
    exact distExpect_mono P hS_le
  linarith [hb1, hb2, hb3, hmart]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
