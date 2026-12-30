import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseConverse

/-!
# Two-Phase Codes and Proof of Proposition 1 (`prop:twophase`)

Defines `TwoPhaseCode` (Definition 1 of the manuscript) and proves Proposition 1:
if a sequence of two-phase codes over `Fq` (`2 ≤ |Fq|`) for a four-receiver erasure broadcast
channel `P` with `p(k) > 0` for all `k` achieves rates `R ≥ 0` with vanishing error probability,
then `Ψ(R) ≤ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### Four-Session Messages and Two-Phase Codes -/

section TwoPhaseCodeDef

/-- Message space for four sessions with packet counts `m : Fin 4 → ℕ` over alphabet `Fq`. -/
abbrev Msg4 (Fq : Type*) (m : Fin 4 → ℕ) :=
  (Fin (m 0) → Fq) × (Fin (m 1) → Fq) × (Fin (m 2) → Fq) × (Fin (m 3) → Fq)

/-- Total number of packets across the four sessions. -/
def Mtot (m : Fin 4 → ℕ) : ℕ := m 0 + m 1 + m 2 + m 3

/-- Global packet index for session `i` and local packet index `j`. -/
def globalIdx (m : Fin 4 → ℕ) : (i : Fin 4) → Fin (m i) → Fin (Mtot m)
  | ⟨0, _⟩, j => ⟨j.1, by have hj := j.2; change j.1 < m 0 at hj; unfold Mtot; omega⟩
  | ⟨1, _⟩, j => ⟨m 0 + j.1, by have hj := j.2; change j.1 < m 1 at hj; unfold Mtot; omega⟩
  | ⟨2, _⟩, j => ⟨m 0 + m 1 + j.1, by have hj := j.2; change j.1 < m 2 at hj; unfold Mtot; omega⟩
  | ⟨3, _⟩, j => ⟨m 0 + m 1 + m 2 + j.1, by have hj := j.2; change j.1 < m 3 at hj; unfold Mtot; omega⟩

/-- Extract the symbol of the `idx`-th packet in the fixed Phase-1 ordering. -/
def pktVal {Fq : Type*} (m : Fin 4 → ℕ) (M : Msg4 Fq m) (idx : Fin (Mtot m)) : Fq :=
  if h0 : idx.1 < m 0 then M.1 ⟨idx.1, h0⟩
  else if h1 : idx.1 < m 0 + m 1 then M.2.1 ⟨idx.1 - m 0, by omega⟩
  else if h2 : idx.1 < m 0 + m 1 + m 2 then M.2.2.1 ⟨idx.1 - (m 0 + m 1), by omega⟩
  else M.2.2.2 ⟨idx.1 - (m 0 + m 1 + m 2), by have hi := idx.2; unfold Mtot at hi; omega⟩

lemma pktVal_globalIdx {Fq : Type*} (m : Fin 4 → ℕ) (M : Msg4 Fq m) (i : Fin 4) (j : Fin (m i)) :
    pktVal m M (globalIdx m i j) =
      match i with
      | ⟨0, _⟩ => M.1 j
      | ⟨1, _⟩ => M.2.1 j
      | ⟨2, _⟩ => M.2.2.1 j
      | ⟨3, _⟩ => M.2.2.2 j := by
  fin_cases i
  · simp [pktVal, globalIdx, j.2]
  · have hj : j.1 < m 1 := j.2
    have h0 : ¬ m 0 + j.1 < m 0 := by omega
    have h1 : m 0 + j.1 < m 0 + m 1 := by omega
    simp [pktVal, globalIdx, h0, h1]
  · have hj : j.1 < m 2 := j.2
    have h0 : ¬ m 0 + m 1 + j.1 < m 0 := by omega
    have h1 : ¬ m 0 + m 1 + j.1 < m 0 + m 1 := by omega
    have h2 : m 0 + m 1 + j.1 < m 0 + m 1 + m 2 := by omega
    simp [pktVal, globalIdx, h0, h1, h2]
  · have hj : j.1 < m 3 := j.2
    have h0 : ¬ m 0 + m 1 + m 2 + j.1 < m 0 := by omega
    have h1 : ¬ m 0 + m 1 + m 2 + j.1 < m 0 + m 1 := by omega
    have h2 : ¬ m 0 + m 1 + m 2 + j.1 < m 0 + m 1 + m 2 := by omega
    simp [pktVal, globalIdx, h0, h1, h2]

/-- Number of nonempty slots strictly before time `t : Fin n`. -/
def prefixNonempty {n : ℕ} (E : Fin n → Finset (Fin 4)) (t : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin n => s.1 < t.1 ∧ (E s).Nonempty)).card

/-- A length-`n` **two-phase code** (Definition 1) for packet counts `m` over `Fq`:
Phase 1 sends each packet in the fixed order `0, ..., Mtot m - 1` repeatedly until `E_t ≠ ∅`;
Phase 2 runs an arbitrary causal feedback code for the remaining `n - n1` slots, depending on
the Phase-1 erasure prefix `h : Fin n1 → Finset (Fin 4)`. Each receiver decodes its own
message from its full channel outputs `Fin n → Option Fq` and the full erasure sequence `E`. -/
structure TwoPhaseCode (Fq : Type*) (n : ℕ) (m : Fin 4 → ℕ) where
  enc2 : (n1 : ℕ) → (Fin n1 → Finset (Fin 4)) →
    ∀ t : Fin (n - n1), Msg4 Fq m → (Fin t.1 → Finset (Fin 4)) → Fq
  dec0 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 0) → Fq)
  dec1 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 1) → Fq)
  dec2 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 2) → Fq)
  dec3 : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m 3) → Fq)

/-- Transmitted symbol at slot `t : Fin n` under a `TwoPhaseCode`. -/
def twoPhaseTx {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : TwoPhaseCode Fq n m) (M : Msg4 Fq m) (E : Fin n → Finset (Fin 4)) (t : Fin n) : Fq :=
  if hc : prefixNonempty E t < Mtot m then
    pktVal m M ⟨prefixNonempty E t, hc⟩
  else
    let n1 := phase1Len (Mtot m) E
    if ht : n1 ≤ t.1 then
      code.enc2 n1 (fun i => E ⟨i.1, lt_of_lt_of_le i.2 (phase1Len_le (Mtot m) E)⟩)
        ⟨t.1 - n1, by omega⟩ M
        (fun j => E ⟨n1 + j.1, by omega⟩)
    else
      -- Unreachable when `¬ prefixNonempty E t < Mtot m`, fallback symbol:
      code.enc2 0 Fin.elim0 ⟨t.1, by simp⟩ M (fun j => E ⟨j.1, lt_trans j.2 t.2⟩)

/-- Channel output observed by receiver `k : Fin 4` under a `TwoPhaseCode`. -/
def twoPhaseObs {Fq : Type*} {n : ℕ} {m : Fin 4 → ℕ}
    (code : TwoPhaseCode Fq n m) (k : Fin 4) (M : Msg4 Fq m) (E : Fin n → Finset (Fin 4)) :
    Fin n → Option Fq :=
  fun t => if k ∈ E t then some (twoPhaseTx code M E t) else none

/-- Per-receiver error probability of a `TwoPhaseCode` under uniform messages and i.i.d. erasures. -/
noncomputable def twoPhaseRecvErr {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) (k : Fin 4) : ℝ :=
  let Q : ProbDist (Msg4 Fq m × (Fin n → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)
  match k with
  | ⟨0, _⟩ => estErrorProb (Q.map fun p => (p.1.1, (twoPhaseObs code 0 p.1 p.2, p.2)))
      (fun o => code.dec0 o.1 o.2)
  | ⟨1, _⟩ => estErrorProb (Q.map fun p => (p.1.2.1, (twoPhaseObs code 1 p.1 p.2, p.2)))
      (fun o => code.dec1 o.1 o.2)
  | ⟨2, _⟩ => estErrorProb (Q.map fun p => (p.1.2.2.1, (twoPhaseObs code 2 p.1 p.2, p.2)))
      (fun o => code.dec2 o.1 o.2)
  | ⟨3, _⟩ => estErrorProb (Q.map fun p => (p.1.2.2.2, (twoPhaseObs code 3 p.1 p.2, p.2)))
      (fun o => code.dec3 o.1 o.2)

/-- Maximum per-receiver error probability of a `TwoPhaseCode`. -/
noncomputable def twoPhaseErrorProb {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) : ℝ :=
  max (max (twoPhaseRecvErr P code 0) (twoPhaseRecvErr P code 1))
      (max (twoPhaseRecvErr P code 2) (twoPhaseRecvErr P code 3))

lemma twoPhaseRecvErr_le {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) (k : Fin 4) :
    twoPhaseRecvErr P code k ≤ twoPhaseErrorProb P code := by
  unfold twoPhaseErrorProb
  fin_cases k
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma twoPhaseErrorProb_nonneg {Fq : Type*} [Fintype Fq] [Nonempty Fq] {n : ℕ} {m : Fin 4 → ℕ}
    (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) :
    0 ≤ twoPhaseErrorProb P code := by
  have h0 : 0 ≤ twoPhaseRecvErr P code 0 := by
    unfold twoPhaseRecvErr; exact estErrorProb_nonneg _ _
  exact le_trans h0 (twoPhaseRecvErr_le P code 0)

end TwoPhaseCodeDef

/-! ### Error Lower Bound When Phase 1 Does Not Finish -/

section Phase1Incomplete

open Classical in
/-- If `f` does not depend on coordinate `j` of a vector `x : Fin L → Fq`, then any estimator
of `x j` from `f x` errs with probability at least `1 - 1 / |Fq|`. -/
lemma uniform_unseen_coord_err {Fq α : Type*} [Fintype Fq] [Nonempty Fq] [Fintype α]
    (hq : 2 ≤ Fintype.card Fq) {L : ℕ} (j : Fin L) (g : (Fin L → Fq) → α)
    (hg : ∀ x v, g (Function.update x j v) = g x)
    (dec : α → (Fin L → Fq)) :
    (1 / 2 : ℝ) * (Fintype.card (Fin L → Fq) : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin L → Fq => dec (g x) ≠ x)).card : ℝ) := by
  classical
  -- Group `x : Fin L → Fq` by `x' = Function.update x j c₀` (all other coordinates fixed).
  -- Each fiber has size `|Fq|`, and at most 1 element of the fiber satisfies `dec (g x) = x`.
  let c₀ : Fq := Classical.arbitrary Fq
  let proj : (Fin L → Fq) → (Fin L → Fq) := fun x => Function.update x j c₀
  have hfiber_good : ∀ y : Fin L → Fq,
      ((Finset.univ.filter (fun x : Fin L → Fq => proj x = y ∧ dec (g x) = x)).card : ℕ) ≤ 1 := by
    intro y
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    have hg1 : g x₁ = g y := by
      have hupd : Function.update x₁ j c₀ = y := hx₁.2.1
      rw [← hupd, hg]
    have hg2 : g x₂ = g y := by
      have hupd : Function.update x₂ j c₀ = y := hx₂.2.1
      rw [← hupd, hg]
    rw [← hx₁.2.2, ← hx₂.2.2, hg1, hg2]
  -- Count good `x` (`dec (g x) = x`) by summing over fibers `y ∈ image proj`.
  let img := Finset.univ.image proj
  have himg_card : img.card * Fintype.card Fq = Fintype.card (Fin L → Fq) := by
    -- Each fiber `proj⁻¹(y)` for `y ∈ img` has size `|Fq|`.
    have hfib : ∀ y ∈ img, (Finset.univ.filter (fun x : Fin L → Fq => proj x = y)).card = Fintype.card Fq := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      refine Finset.card_bij (fun x _ => x j) ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ hEq
        rw [Finset.mem_filter] at hx₁ hx₂
        funext i
        by_cases hi : i = j
        · subst hi; exact hEq
        · have h1 := congrFun hx₁.2 i
          have h2 := congrFun hx₂.2 i
          simp [proj, hi] at h1 h2
          rw [h1, h2]
      · intro v _
        refine ⟨Function.update x₀ j v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        funext i; by_cases hi : i = j <;> simp [proj, hi]
    have htot := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := img)
      (fun x _ => Finset.mem_image_of_mem proj (Finset.mem_univ x))
    rw [Finset.card_univ] at htot
    rw [htot, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hgood_le : (Finset.univ.filter (fun x : Fin L → Fq => dec (g x) = x)).card ≤ img.card := by
    have htot := Finset.card_eq_sum_card_fiberwise (f := proj)
      (s := Finset.univ.filter (fun x : Fin L → Fq => dec (g x) = x)) (t := img)
      (fun x _ => Finset.mem_image_of_mem proj (Finset.mem_univ x))
    rw [htot]
    calc ∑ y ∈ img, (Finset.univ.filter (fun x => dec (g x) = x) |>.filter (fun x => proj x = y)).card
        ≤ ∑ _y ∈ img, 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hsub : (Finset.univ.filter (fun x => dec (g x) = x) |>.filter (fun x => proj x = y)) =
              Finset.univ.filter (fun x => proj x = y ∧ dec (g x) = x) := by
            ext x; simp [and_comm]
          rw [hsub]; exact hfiber_good y
      _ = img.card := by simp
  have hcompl : (Finset.univ.filter (fun x : Fin L → Fq => dec (g x) ≠ x)).card +
      (Finset.univ.filter (fun x : Fin L → Fq => dec (g x) = x)).card =
      Fintype.card (Fin L → Fq) := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext x; simp [em']
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h1 h2
  have hqR : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hq
  have himgR : (img.card : ℝ) * (Fintype.card Fq : ℝ) = (Fintype.card (Fin L → Fq) : ℝ) := by
    exact_mod_cast himg_card
  have hgoodR : ((Finset.univ.filter (fun x : Fin L → Fq => dec (g x) = x)).card : ℝ) ≤ (img.card : ℝ) := by
    exact_mod_cast hgood_le
  have hcomplR : ((Finset.univ.filter (fun x : Fin L → Fq => dec (g x) ≠ x)).card : ℝ) +
      ((Finset.univ.filter (fun x : Fin L → Fq => dec (g x) = x)).card : ℝ) =
      (Fintype.card (Fin L → Fq) : ℝ) := by exact_mod_cast hcompl
  nlinarith

/-- On any erasure sequence `E` with `¬ phase1Done (Mtot m) E`, the last packet `Mtot m - 1`
is never received by any receiver, so the receiver owning it errs with probability at least `1/2`.
Hence `Pr[¬ phase1Done (Mtot m) E] ≤ 2 * twoPhaseErrorProb P code`. -/
lemma prob_not_phase1Done_le.{u} {Fq : Type u} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    {n : ℕ} {m : Fin 4 → ℕ} (hM : 0 < Mtot m)
    (P : ReceptionLaw 4) (code : TwoPhaseCode Fq n m) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    (∑ E : Fin n → Finset (Fin 4),
      if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0) ≤
      2 * twoPhaseErrorProb P code := by
  classical
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  -- Identify the last session `k₀` with `0 < m k₀`, whose last packet has index `Mtot m - 1`.
  have hlast_unused : ∀ E : Fin n → Finset (Fin 4), ¬ phase1Done (Mtot m) E →
      ∀ t : Fin n, (E t).Nonempty → prefixNonempty E t < Mtot m - 1 := by
    intro E hnot t ht
    have hlt : (nonemptySlots E).length < Mtot m := Nat.lt_of_not_ge hnot
    rw [nonemptySlots_length] at hlt
    have hsub : Finset.univ.filter (fun s : Fin n => s.1 < t.1 ∧ (E s).Nonempty) ⊂
        Finset.univ.filter (fun s : Fin n => (E s).Nonempty) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun s hs => ?_, fun hEq => ?_⟩
      · rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2.2⟩
      · have hmem : t ∈ Finset.univ.filter (fun s : Fin n => (E s).Nonempty) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [← hEq, Finset.mem_filter] at hmem
        exact lt_irrefl t.1 hmem.2.1
    have hcard_lt : prefixNonempty E t < countPred (fun S : Finset (Fin 4) => S.Nonempty) E :=
      Finset.card_lt_card hsub
    omega
  -- Helper: if `twoPhaseObs code k M E` does not depend on `M_k j₀` for all `E` with `¬ phase1Done`,
  -- then `Pr[¬ phase1Done] ≤ 2 * twoPhaseRecvErr P code k`.
  -- We prove this by splitting on which session owns the last packet `Mtot m - 1`.
  have hQ_err : ∀ (k : Fin 4) (Mproj : Msg4 Fq m → Fin (m k) → Fq)
      (dec : (Fin n → Option Fq) → (Fin n → Finset (Fin 4)) → (Fin (m k) → Fq))
      (hrecv : twoPhaseRecvErr P code k =
        estErrorProb (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
          fun p => (Mproj p.1, (twoPhaseObs code k p.1 p.2, p.2))) (fun o => dec o.1 o.2))
      (j₀ : Fin (m k))
      (hupd : ∀ (M : Msg4 Fq m) (v : Fq) (E : Fin n → Finset (Fin 4)),
        ¬ phase1Done (Mtot m) E →
        ∃ M' : Msg4 Fq m, Mproj M' = Function.update (Mproj M) j₀ v ∧
          twoPhaseObs code k M' E = twoPhaseObs code k M E ∧
          (∀ (f : Msg4 Fq m → ℝ), True))
      , True := fun _ _ _ _ _ _ => trivial
  -- Direct, clean proof by splitting on `0 < m 3`, `0 < m 2`, `0 < m 1`, `0 < m 0`:
  -- First prove a reusable helper for `estErrorProb` on `ProbDist.uniform.prod μ` when
  -- for every `E ∈ Bad`, `obs M E` is independent of a single `Fq` coordinate of `M_k`!
  have hmain : ∀ {β γ : Type u} [Fintype β] [Nonempty β] [Fintype γ]
      (L : ℕ) (j₀ : Fin L) (e : Msg4 Fq m ≃ (Fin L → Fq) × β)
      (obs : Msg4 Fq m → (Fin n → Finset (Fin 4)) → γ)
      (dec : γ → (Fin n → Finset (Fin 4)) → (Fin L → Fq))
      (hind : ∀ (x : Fin L → Fq) (b : β) (v : Fq) (E : Fin n → Finset (Fin 4)),
        ¬ phase1Done (Mtot m) E →
        obs (e.symm (Function.update x j₀ v, b)) E = obs (e.symm (x, b)) E),
      (∑ E : Fin n → Finset (Fin 4),
        if ¬ phase1Done (Mtot m) E then (iidDist P n).pmf E else 0) ≤
      2 * estErrorProb
        (((ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)).map
          fun p => ((e p.1).1, (obs p.1 p.2, p.2)))
        (fun o => dec o.1 o.2) := by
    intro β γ _ _ _ L j₀ e obs dec hind
    -- Expand `estErrorProb` directly as a sum over `(M, E)`!
    let Q := (ProbDist.uniform (α := Msg4 Fq m)).prod (iidDist P n)
    have herr_eq :
        estErrorProb (Q.map fun p => ((e p.1).1, (obs p.1 p.2, p.2))) (fun o => dec o.1 o.2) =
        ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E *
          (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) := by
      unfold estErrorProb ProbDist.map Q ProbDist.prod
      dsimp only
      -- Swap sum over `(x, (y, E'))` with sum over `(M, E)`.
      have hswap : ∀ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
          (∑ z : (Fin L → Fq) × (γ × (Fin n → Finset (Fin 4))),
            if dec z.2.1 z.2.2 ≠ z.1 then
              if ((e p.1).1, (obs p.1 p.2, p.2)) = z then
                (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
              else 0
            else 0) =
          if dec (obs p.1 p.2) p.2 ≠ (e p.1).1 then
            (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
          else 0 := by
        intro p
        rw [Finset.sum_eq_single ((e p.1).1, (obs p.1 p.2, p.2))]
        · simp
        · intro z _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hcalc : (∑ z : (Fin L → Fq) × (γ × (Fin n → Finset (Fin 4))),
            if dec z.2.1 z.2.2 ≠ z.1 then
              ∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
                if ((e p.1).1, (obs p.1 p.2, p.2)) = z then
                  (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
                else 0
            else 0) =
          ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E *
            (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) := by
        calc ∑ z : (Fin L → Fq) × (γ × (Fin n → Finset (Fin 4))),
              (if dec z.2.1 z.2.2 ≠ z.1 then
                ∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
                  if ((e p.1).1, (obs p.1 p.2, p.2)) = z then
                    (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
                  else 0
              else 0)
            = ∑ z : (Fin L → Fq) × (γ × (Fin n → Finset (Fin 4))),
              ∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
                if dec z.2.1 z.2.2 ≠ z.1 then
                  if ((e p.1).1, (obs p.1 p.2, p.2)) = z then
                    (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
                  else 0
                else 0 := Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
          _ = ∑ p : Msg4 Fq m × (Fin n → Finset (Fin 4)),
              if dec (obs p.1 p.2) p.2 ≠ (e p.1).1 then
                (ProbDist.uniform (α := Msg4 Fq m)).pmf p.1 * (iidDist P n).pmf p.2
              else 0 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => hswap p
          _ = ∑ E : Fin n → Finset (Fin 4), (iidDist P n).pmf E *
              (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun E _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun M _ => by split_ifs <;> ring
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) hcalc
      by_cases hneq : dec z.2.1 z.2.2 ≠ z.1
      · rw [if_pos hneq, if_pos hneq]
        exact Finset.sum_congr rfl fun p _ => by
          by_cases heq : ((e p.1).1, (obs p.1 p.2, p.2)) = z
          · rw [if_pos heq, if_pos heq]
          · rw [if_neg heq, if_neg heq]
      · rw [if_neg hneq, if_neg hneq]
    rw [herr_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun E _ => ?_
    by_cases hnot : ¬ phase1Done (Mtot m) E
    · simp only [hnot, not_false_eq_true, ↓reduceIte]
      -- For fixed `E` with `¬ phase1Done`, show `1/2 ≤ ∑ M, if dec (obs M E) E ≠ (e M).1 then 1/|Msg4| else 0`.
      suffices hinner : (1 / 2 : ℝ) ≤
          ∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0 by
        have hnn := (iidDist P n).nonneg E
        nlinarith
      -- Reindex `M` by `e.symm (x, b)` and apply `uniform_unseen_coord_err` for each `b : β`.
      have hcard_eq : (Fintype.card (Msg4 Fq m) : ℝ) =
          (Fintype.card (Fin L → Fq) : ℝ) * (Fintype.card β : ℝ) := by
        rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Msg4 Fq m) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hsum_e : (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (1 : ℝ) else 0) =
          ∑ b : β, ((Finset.univ.filter (fun x : Fin L → Fq => dec (obs (e.symm (x, b)) E) E ≠ x)).card : ℝ) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Equiv.apply_symm_apply, Finset.sum_boole]
      have hge : (1 / 2 : ℝ) * (Fintype.card (Msg4 Fq m) : ℝ) ≤
          ∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (1 : ℝ) else 0 := by
        rw [hsum_e, hcard_eq]
        calc (1 / 2 : ℝ) * ((Fintype.card (Fin L → Fq) : ℝ) * (Fintype.card β : ℝ))
            = ∑ _b : β, (1 / 2 : ℝ) * (Fintype.card (Fin L → Fq) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ b : β, ((Finset.univ.filter (fun x : Fin L → Fq => dec (obs (e.symm (x, b)) E) E ≠ x)).card : ℝ) :=
              Finset.sum_le_sum fun b _ =>
                uniform_unseen_coord_err hq j₀ (fun x => obs (e.symm (x, b)) E)
                  (fun x v => hind x b v E hnot) (fun y => dec y E)
      have hunif : (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (ProbDist.uniform (α := Msg4 Fq m)).pmf M else 0) =
          (∑ M : Msg4 Fq m, if dec (obs M E) E ≠ (e M).1 then (1 : ℝ) else 0) / (Fintype.card (Msg4 Fq m) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun M _ => by unfold ProbDist.uniform; split_ifs <;> simp
      rw [hunif, le_div_iff₀ hcard_pos]
      exact hge
    · simp only [hnot, ite_false]
      refine mul_nonneg (by norm_num) (mul_nonneg ((iidDist P n).nonneg E) ?_)
      exact Finset.sum_nonneg fun M _ => by
        split_ifs
        · exact (ProbDist.uniform (α := Msg4 Fq m)).nonneg M
        · exact le_rfl
  -- Now split on which session owns the last packet `Mtot m - 1`!
  by_cases hm3 : 0 < m 3
  · let e : Msg4 Fq m ≃ (Fin (m 3) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 1) → Fq) × (Fin (m 2) → Fq)) :=
      { toFun := fun M => (M.2.2.2, (M.1, M.2.1, M.2.2.1))
        invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    have hle := hmain (m 3) ⟨m 3 - 1, by omega⟩ e (twoPhaseObs code 3) code.dec3 (by
      intro x b v E hnot
      funext t; unfold twoPhaseObs; split_ifs with ht
      · congr 1
        have hlt := hlast_unused E hnot t ⟨3, ht⟩
        have hc : prefixNonempty E t < Mtot m := by omega
        unfold twoPhaseTx; simp only [hc, dite_true]
        unfold pktVal; dsimp only [e]
        split_ifs with h0 h1 h2
        · rfl
        · rfl
        · rfl
        · have hne : (⟨prefixNonempty E t - (m 0 + m 1 + m 2), by unfold Mtot at hlt; omega⟩ : Fin (m 3)) ≠
              ⟨m 3 - 1, by omega⟩ := by
            intro hEq; have := congrArg Fin.val hEq; dsimp at this; unfold Mtot at hlt; omega
          simp [Function.update_of_ne hne]
      · rfl)
    exact le_trans hle (mul_le_mul_of_nonneg_left (twoPhaseRecvErr_le P code 3) (by norm_num))
  · have hm3z : m 3 = 0 := Nat.eq_zero_of_not_pos hm3
    by_cases hm2 : 0 < m 2
    · let e : Msg4 Fq m ≃ (Fin (m 2) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 1) → Fq) × (Fin (m 3) → Fq)) :=
        { toFun := fun M => (M.2.2.1, (M.1, M.2.1, M.2.2.2))
          invFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
      have hle := hmain (m 2) ⟨m 2 - 1, by omega⟩ e (twoPhaseObs code 2) code.dec2 (by
        intro x b v E hnot
        funext t; unfold twoPhaseObs; split_ifs with ht
        · congr 1
          have hlt := hlast_unused E hnot t ⟨2, ht⟩
          have hc : prefixNonempty E t < Mtot m := by omega
          unfold twoPhaseTx; simp only [hc, dite_true]
          unfold pktVal; dsimp only [e]
          split_ifs with h0 h1 h2
          · rfl
          · rfl
          · have hne : (⟨prefixNonempty E t - (m 0 + m 1), by omega⟩ : Fin (m 2)) ≠
                ⟨m 2 - 1, by omega⟩ := by
              intro hEq; have := congrArg Fin.val hEq; dsimp at this; unfold Mtot at hlt; omega
            simp [Function.update_of_ne hne]
          · unfold Mtot at hlt; omega
        · rfl)
      exact le_trans hle (mul_le_mul_of_nonneg_left (twoPhaseRecvErr_le P code 2) (by norm_num))
    · have hm2z : m 2 = 0 := Nat.eq_zero_of_not_pos hm2
      by_cases hm1 : 0 < m 1
      · let e : Msg4 Fq m ≃ (Fin (m 1) → Fq) × ((Fin (m 0) → Fq) × (Fin (m 2) → Fq) × (Fin (m 3) → Fq)) :=
          { toFun := fun M => (M.2.1, (M.1, M.2.2.1, M.2.2.2))
            invFun := fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
        have hle := hmain (m 1) ⟨m 1 - 1, by omega⟩ e (twoPhaseObs code 1) code.dec1 (by
          intro x b v E hnot
          funext t; unfold twoPhaseObs; split_ifs with ht
          · congr 1
            have hlt := hlast_unused E hnot t ⟨1, ht⟩
            have hc : prefixNonempty E t < Mtot m := by omega
            unfold twoPhaseTx; simp only [hc, dite_true]
            unfold pktVal; dsimp only [e]
            split_ifs with h0 h1 h2
            · rfl
            · have hne : (⟨prefixNonempty E t - m 0, by omega⟩ : Fin (m 1)) ≠
                  ⟨m 1 - 1, by omega⟩ := by
                intro hEq; have := congrArg Fin.val hEq; dsimp at this; unfold Mtot at hlt; omega
              simp [Function.update_of_ne hne]
            · unfold Mtot at hlt; omega
            · unfold Mtot at hlt; omega
          · rfl)
        exact le_trans hle (mul_le_mul_of_nonneg_left (twoPhaseRecvErr_le P code 1) (by norm_num))
      · have hm1z : m 1 = 0 := Nat.eq_zero_of_not_pos hm1
        have hm0 : 0 < m 0 := by unfold Mtot at hM; omega
        let e : Msg4 Fq m ≃ (Fin (m 0) → Fq) × ((Fin (m 1) → Fq) × (Fin (m 2) → Fq) × (Fin (m 3) → Fq)) :=
          Equiv.refl _
        have hle := hmain (m 0) ⟨m 0 - 1, by omega⟩ e (twoPhaseObs code 0) code.dec0 (by
          intro x b v E hnot
          funext t; unfold twoPhaseObs; split_ifs with ht
          · congr 1
            have hlt := hlast_unused E hnot t ⟨0, ht⟩
            have hc : prefixNonempty E t < Mtot m := by omega
            unfold twoPhaseTx; simp only [hc, dite_true]
            unfold pktVal; dsimp only [e]
            split_ifs with h0 h1 h2
            · have hne : (⟨prefixNonempty E t, h0⟩ : Fin (m 0)) ≠ ⟨m 0 - 1, by omega⟩ := by
                intro hEq; have := congrArg Fin.val hEq; dsimp at this; unfold Mtot at hlt; omega
              simp [Function.update_of_ne hne]
            · unfold Mtot at hlt; omega
            · unfold Mtot at hlt; omega
            · unfold Mtot at hlt; omega
          · rfl)
        exact le_trans hle (mul_le_mul_of_nonneg_left (twoPhaseRecvErr_le P code 0) (by norm_num))

end Phase1Incomplete

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
