import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Derand
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreePath
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 7 (`thm:deterministic`): Deterministic Speculative Alternating-Bit Linear Coding -/

/-- A rate `R ∈ (0, 1]` is deterministically achievable over `BEC(ε)` by fixed-order
non-adaptive simulations if for every `δ > 0` and sufficiently large `T`, every `T`-round
alternating protocol has a deterministic `OrderedStrategy` of length `N ≤ T / R` with
worst-case erasure error `≤ δ`. -/
def DetAchievable (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (R : ℝ) : Prop :=
  0 < R ∧ R ≤ 1 ∧
  ∀ δ > 0, ∃ T0 : ℕ, ∀ T ≥ T0, ∀ (X Y : Type) [Fintype X] [Fintype Y],
    ∀ (p : AlternatingProtocol X Y T),
      ∃ N : ℕ, (T : ℝ) ≥ R * (N : ℝ) ∧
        ∃ s : OrderedStrategy X Y T N,
          ∀ (x : X) (y : Y),
            maskExpect ε hε hε' (fun e =>
              if s.outputs x y e = (p.transcript x y, p.transcript x y) then 0 else 1) ≤ δ

/-- Deterministic non-adaptive interactive capacity `C_det(ε)`. -/
noncomputable def detCapacity (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) : ℝ :=
  sSup (insert 0 {R | DetAchievable ε hε hε' R})

/-- Every deterministic `OrderedStrategy` is a `PrivateSimulation` (with trivial `Unit` coins),
hence `C_det(ε) ≤ C_int(ε)`. -/
theorem detCapacity_le_privateCapacity {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    detCapacity ε hε hε' ≤ privateCapacity ε hε hε' := by
  have hbdd : BddAbove (insert 0 {R | PrivateAchievable ε hε hε' R}) :=
    ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.1.2⟩
  apply csSup_le (Set.insert_nonempty 0 _)
  rintro R (rfl | hR)
  · exact le_csSup hbdd (Set.mem_insert 0 _)
  · refine le_csSup hbdd (Set.mem_insert_of_mem _ ⟨⟨hR.1, hR.2.1⟩, fun δ hδ => ?_⟩)
    obtain ⟨T0, hT0⟩ := hR.2.2 δ hδ
    refine ⟨T0, fun T hT => ?_⟩
    obtain ⟨N, hNR, s, hs⟩ := hT0 T hT (TreeInput T 0) (TreeInput T 1) (treeProtocol T)
    refine ⟨N, (le_div_iff₀ hR.1).mpr (by linarith), ?_⟩
    let sim : PrivateSimulation (TreeInput T 0) (TreeInput T 1) T N :=
      { schedule := s.schedule
        aliceTapes := 1
        bobTapes := 1
        aliceLaw := ProbDist.uniform
        bobLaw := ProbDist.uniform
        alice := fun _ => ⟨s.alice, s.decodeAlice⟩
        bob := fun _ => ⟨s.bob, s.decodeBob⟩ }
    refine ⟨sim, fun x y => ?_⟩
    have hsim : sim.error ε hε hε' (treeProtocol T) x y =
        maskExpect ε hε hε' (fun e =>
          if s.outputs x y e = ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y)
          then 0 else 1) := by
      simp only [sim, PrivateSimulation.error, PrivateSimulation.fixed, ProbDist.uniform, maskExpect,
        Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one, one_mul]
      apply Finset.sum_congr rfl; intro e _
      by_cases h : s.outputs x y e = ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y) <;> simp [h]
    rw [hsim]
    exact hs x y

/-! #### Linear erasure coding over `F_2^k` -/

/-- Nonzero vectors in `F_2^k = Fin k → ZMod 2`. -/
abbrev NonzeroVec (k : ℕ) := {v : Fin k → ZMod 2 // v ≠ 0}

instance instFintypeNonzeroVec (k : ℕ) : Fintype (NonzeroVec k) :=
  Subtype.fintype (fun v : Fin k → ZMod 2 => v ≠ 0)

/-- `NonzeroVec k` is nonempty whenever `k ≥ 1`. -/
theorem nonempty_nonzeroVec {k : ℕ} (hk : 1 ≤ k) : Nonempty (NonzeroVec k) := by
  refine ⟨⟨fun _ => 1, ?_⟩⟩
  intro h
  have h0 := congrFun h ⟨0, hk⟩
  exact one_ne_zero h0

/-- A generator matrix `G : Fin b → NonzeroVec k` succeeds under erasure mask `e : Fin b → Bool`
iff its unerased columns span `Fin k → ZMod 2`. -/
def spansAfterErasure {k b : ℕ} (G : Fin b → NonzeroVec k) (e : Fin b → Bool) : Prop :=
  Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | ∃ j : Fin b, e j = false ∧ (G j).1 = v} = ⊤

/-- Boolean conversion to/from `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Linear encoding `m ↦ m^T G ∈ Bool^b` over `F_2`. -/
def linearEncode {k b : ℕ} (G : Fin b → NonzeroVec k) (m : Fin k → Bool) (j : Fin b) : Bool :=
  zmod2ToBool (∑ i : Fin k, boolToZMod2 (m i) * (G j).1 i)

/-- If the unerased columns of `G` span `F_2^k`, then the unerased codeword bits uniquely determine `m`. -/
theorem linearEncode_injective_of_spans {k b : ℕ} (G : Fin b → NonzeroVec k) (e : Fin b → Bool)
    (hspan : spansAfterErasure G e) (m₁ m₂ : Fin k → Bool)
    (heq : ∀ j : Fin b, e j = false → linearEncode G m₁ j = linearEncode G m₂ j) :
    m₁ = m₂ := by
  let d : Fin k → ZMod 2 := fun i => boolToZMod2 (m₁ i) - boolToZMod2 (m₂ i)
  have hker : ∀ v ∈ Submodule.span (ZMod 2)
      {v : Fin k → ZMod 2 | ∃ j : Fin b, e j = false ∧ (G j).1 = v},
      ∑ i : Fin k, d i * v i = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro v ⟨j, hj, rfl⟩
      have hj_eq := congrArg boolToZMod2 (heq j hj)
      simp only [linearEncode, boolToZMod2_zmod2ToBool] at hj_eq
      calc ∑ i : Fin k, d i * (G j).1 i
          = (∑ i : Fin k, boolToZMod2 (m₁ i) * (G j).1 i) -
            (∑ i : Fin k, boolToZMod2 (m₂ i) * (G j).1 i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [d]; ring
        _ = 0 := sub_eq_zero.mpr hj_eq
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ i : Fin k, d i * (c * x i) = c * ∑ i : Fin k, d i * x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hx, mul_zero]
  funext i₀
  have hmem : Pi.single i₀ (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | ∃ j : Fin b, e j = false ∧ (G j).1 = v} := by
    rw [hspan]; trivial
  have h0 := hker (Pi.single i₀ (1 : ZMod 2)) hmem
  have hdi : d i₀ = 0 := by
    rw [Finset.sum_eq_single i₀] at h0
    · simpa [Pi.single_eq_same] using h0
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  have hbm : boolToZMod2 (m₁ i₀) = boolToZMod2 (m₂ i₀) := sub_eq_zero.mp hdi
  have := congrArg zmod2ToBool hbm
  simpa [zmod2ToBool_boolToZMod2] using this

/-- Zero-error linear erasure decoder: returns `some m` iff the observed unerased columns span
`F_2^k` and `m` matches every observed bit; returns `none` otherwise. -/
noncomputable def linearDecode {k b : ℕ} (G : Fin b → NonzeroVec k)
    (obs : Fin b → Option Bool) : Option (Fin k → Bool) :=
  let e : Fin b → Bool := fun j => (obs j).isNone
  if hspan : spansAfterErasure G e then
    if hex : ∃ m : Fin k → Bool, ∀ j : Fin b, obs j = none ∨ obs j = some (linearEncode G m j) then
      some hex.choose
    else none
  else none

/-- Exact decoding specification: `linearDecode G obs = some m` iff `spansAfterErasure G e`. -/
theorem linearDecode_spec {k b : ℕ} (G : Fin b → NonzeroVec k) (e : Fin b → Bool)
    (m : Fin k → Bool) :
    linearDecode G (fun j => if e j then none else some (linearEncode G m j)) =
      if spansAfterErasure G e then some m else none := by
  have he : (fun j : Fin b => (if e j then (none : Option Bool) else some (linearEncode G m j)).isNone) = e := by
    funext j; cases e j <;> rfl
  unfold linearDecode
  dsimp only
  rw [he]
  by_cases hspan : spansAfterErasure G e
  · simp only [hspan, ↓reduceDIte, ↓reduceIte]
    have hex : ∃ m' : Fin k → Bool, ∀ j : Fin b,
        (if e j then none else some (linearEncode G m j)) = none ∨
        (if e j then none else some (linearEncode G m j)) = some (linearEncode G m' j) :=
      ⟨m, fun j => by cases e j <;> simp⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    apply linearEncode_injective_of_spans G e hspan hex.choose m
    intro j hj
    have hmatch := hex.choose_spec j
    simp only [hj, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_or] at hmatch
    exact hmatch.symm
  · simp [hspan]

/-- Expected block-erasure probability `q_k(b, ε)` for a uniform random generator matrix
`G ∈ (F_2^k \ {0})^b` under i.i.d. `BEC(ε)` column erasures. -/
noncomputable def qBlock (k b : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) : ℝ :=
  haveI : Nonempty (NonzeroVec k) := nonempty_nonzeroVec hk
  distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
    maskExpect ε hε hε' (fun e : Fin b → Bool => if spansAfterErasure G e then 0 else 1))

/-- Probabilistic method: there exists a deterministic generator matrix `G*` with block-erasure
probability `q* ≤ qBlock k b hk ε hε hε'`. -/
theorem exists_good_generator {k b : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ∃ G : Fin b → NonzeroVec k,
      maskExpect ε hε hε' (fun e : Fin b → Bool => if spansAfterErasure G e then 0 else 1) ≤
        qBlock k b hk ε hε hε' := by
  haveI : Nonempty (NonzeroVec k) := nonempty_nonzeroVec hk
  by_contra hnone
  push Not at hnone
  have hlt : qBlock k b hk ε hε hε' <
      distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
        maskExpect ε hε hε' (fun e : Fin b → Bool => if spansAfterErasure G e then 0 else 1)) := by
    rw [← distExpect_const (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (qBlock k b hk ε hε hε')]
    unfold distExpect
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro G _
    apply mul_lt_mul_of_pos_left (hnone G)
    simp only [ProbDist.uniform]
    have : 0 < Fintype.card (Fin b → NonzeroVec k) := Fintype.card_pos
    positivity
  exact lt_irrefl _ hlt

/-! #### Speculative alternating-bit epoch protocol -/

/-- Speculative parameters: `adv_s = 2s + 1`, `k_s = s + 2^(s+1)` (`= d_s + 1`). -/
def specAdv (s : ℕ) : ℕ := 2 * s + 1
def specK (s : ℕ) : ℕ := s + 2 ^ (s + 1)

theorem specK_ge_one (s : ℕ) : 1 ≤ specK s := by
  unfold specK
  have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Target prefix depth after epoch `e`: `D(0) = 0`, `D(e) = e * (2s + 1) + 1` for `e ≥ 1`. -/
def epochDepth (s e : ℕ) : ℕ :=
  if e = 0 then 0 else e * specAdv s + 1

/-- Pad an `AlternatingProtocol` past round `T` with `false` so Alice's and Bob's local
evaluations work at any depth without referencing the other party's input. -/
def evalPaddedAlice {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (i : ℕ) (hist : Fin i → Bool) : Bool :=
  if h : i < T then p.alice ⟨i, h⟩ x hist else false

def evalPaddedBob {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (y : Y) (i : ℕ) (hist : Fin i → Bool) : Bool :=
  if h : i < T then p.bob ⟨i, h⟩ y hist else false

def evalPadded {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (party : Bool) (i : ℕ) (hist : Fin i → Bool) : Bool :=
  if party = false then evalPaddedAlice p x i hist else evalPaddedBob p y i hist

/-- Padded ideal transcript of `p` at any depth `i : ℕ` (agrees with `p.transcript x y` for `i < T`). -/
def paddedTranscript {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) : (L : ℕ) → Fin L → Bool
  | 0 => Fin.elim0
  | L + 1 =>
    let prev := paddedTranscript p x y L
    let bit := evalPadded p x y (decide (L % 2 = 1)) L prev
    Fin.snoc prev bit

private theorem paddedTranscript_castLE {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) (i : Fin L₁) :
    paddedTranscript p x y L₂ (Fin.castLE hle i) = paddedTranscript p x y L₁ i := by
  induction L₂ with
  | zero => exact Fin.elim0 (Fin.castLE hle i)
  | succ L₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · simp only [paddedTranscript]
      have hcast : Fin.castLE hle i = (Fin.castLE (Nat.le_of_lt_succ hlt) i).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
      exact ih (Nat.le_of_lt_succ hlt)

private theorem paddedTranscript_eq_transcript {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (i : Fin T) :
    paddedTranscript p x y T i = p.transcript x y i := by
  -- Prove by strong induction on `i.val`
  have hgen : ∀ (k : ℕ) (hk : k < T), paddedTranscript p x y T ⟨k, hk⟩ = p.transcript x y ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h1 : paddedTranscript p x y T ⟨k, hk⟩ = paddedTranscript p x y (k + 1) (Fin.last k) := by
        have hcast : (⟨k, hk⟩ : Fin T) = Fin.castLE hk (Fin.last k) := Fin.ext rfl
        rw [hcast, paddedTranscript_castLE]
      rw [h1, paddedTranscript, Fin.snoc_last, p.transcript_step]
      have hprev : paddedTranscript p x y k = fun j : Fin k => p.transcript x y (Fin.castLE hk.le j) := by
        funext j
        rw [← paddedTranscript_castLE p x y hk.le j]
        exact ih j.val j.isLt (lt_trans j.isLt hk)
      rw [hprev]
      unfold evalPadded
      simp only [hk, ↓reduceDIte]
      by_cases hev : k % 2 = 0
      · have hdec : decide (k % 2 = 1) = false := by simp [hev]
        simp [hev, hdec, evalPaddedAlice, hk]
      · have hdec : decide (k % 2 = 1) = true := by simp [show k % 2 = 1 by omega]
        simp [hev, hdec, evalPaddedBob, hk]
  exact hgen i.val i.isLt

/-- Local state of one party in the deterministic speculative alternating-bit protocol. -/
structure SpecLocal where
  epoch : ℕ
  pref : List Bool

/-- Pack `s`-level speculative tree starting from prefix `pref` of length `L0`, where the speaker
owns parity `party` (and `L0 % 2 ≠ party`, so the opponent owns `L0`, speaker owns `L0 + 1`, etc.).
Returns a list of length `2^(s+1) - 2`. -/
def packSpecTree (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool) (pref : List Bool) :
    (s : ℕ) → List Bool
  | 0 => []
  | s + 1 =>
    let pref0 := pref ++ [false]
    let b0 := evalOwn pref0.length (fun j => pref0[j.val]'j.isLt)
    let pref1 := pref ++ [true]
    let b1 := evalOwn pref1.length (fun j => pref1[j.val]'j.isLt)
    [b0, b1] ++ packSpecTree evalOwn (pref0 ++ [b0]) s ++ packSpecTree evalOwn (pref1 ++ [b1]) s

private theorem packSpecTree_length (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool)
    (pref : List Bool) (s : ℕ) :
    (packSpecTree evalOwn pref s).length = 2 ^ (s + 1) - 2 := by
  induction s generalizing pref with
  | zero => simp [packSpecTree]
  | succ s ih =>
    simp only [packSpecTree, List.length_append, List.length_cons, List.length_nil, ih]
    have hpow : 2 ≤ 2 ^ (s + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hpow2 : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    omega

/-- Unpack `s`-level speculative tree using the listener's own evaluation function `evalListen`. -/
def unpackSpecTree (evalListen : (i : ℕ) → (Fin i → Bool) → Bool) (pref : List Bool) :
    (s : ℕ) → List Bool → List Bool
  | 0, _ => pref
  | s + 1, bits =>
    let oppBit := evalListen pref.length (fun j => pref[j.val]'j.isLt)
    let b0 := bits.getD 0 false
    let b1 := bits.getD 1 false
    let subLen := 2 ^ (s + 1) - 2
    let rest := bits.drop 2
    if oppBit = false then
      unpackSpecTree evalListen (pref ++ [false, b0]) s (rest.take subLen)
    else
      unpackSpecTree evalListen (pref ++ [true, b1]) s (rest.drop subLen)

/-- Exact correctness of `packSpecTree` / `unpackSpecTree`! -/
private theorem unpackSpecTree_packSpecTree {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) (party : Bool) :
    ∀ (s : ℕ) (L0 : ℕ) (pref : List Bool) (hlen : pref.length = L0),
      (∀ (j : Fin L0), pref[j.val]'(by omega) = paddedTranscript p x y L0 j) →
      decide (L0 % 2 = 1) = !party →
      let out := unpackSpecTree (evalPadded p x y (!party)) pref s
        (packSpecTree (evalPadded p x y party) pref s)
      ∃ (hout : out.length = L0 + 2 * s),
        ∀ (j : Fin (L0 + 2 * s)), out[j.val]'(by omega) = paddedTranscript p x y (L0 + 2 * s) j := by
  intro s
  induction s with
  | zero =>
    intro L0 pref hlen hmatch _
    simpa [unpackSpecTree, packSpecTree] using ⟨hlen, hmatch⟩
  | succ s ih =>
    intro L0 pref hlen hmatch hpar
    dsimp only [packSpecTree, unpackSpecTree]
    -- `oppBit` is the padded transcript bit at `L0`!
    have hopp_eq : evalPadded p x y (!party) pref.length (fun j => pref[j.val]'j.isLt) =
        paddedTranscript p x y (L0 + 1) (Fin.last L0) := by
      simp only [paddedTranscript, Fin.snoc_last, ← hpar]
      subst hlen
      congr 1; funext j; exact hmatch j
    set bOpp := evalPadded p x y (!party) pref.length (fun j => pref[j.val]'j.isLt)
    -- `pref ++ [bOpp]` matches `paddedTranscript p x y (L0 + 1)`
    have hpref1_len : (pref ++ [bOpp]).length = L0 + 1 := by simp [hlen]
    have hpref1_match : ∀ (j : Fin (L0 + 1)), (pref ++ [bOpp])[j.val]'(by omega) =
        paddedTranscript p x y (L0 + 1) j := by
      intro j
      by_cases hlt : j.val < L0
      · have hj : j = (⟨j.val, hlt⟩ : Fin L0).castSucc := Fin.ext rfl
        rw [hj, paddedTranscript, Fin.snoc_castSucc, List.getElem_append_left (by omega)]
        exact hmatch ⟨j.val, hlt⟩
      · have hjeq : j = Fin.last L0 := Fin.ext (by simp [Fin.last]; omega)
        subst hjeq
        simp [hlen, ← hopp_eq]
    -- Next bit `bOwn` is the padded transcript bit at `L0 + 1`!
    have hpar1 : decide ((L0 + 1) % 2 = 1) = party := by
      cases party <;> simp at hpar ⊢ <;> omega
    have hown_eq : evalPadded p x y party (pref ++ [bOpp]).length (fun j => (pref ++ [bOpp])[j.val]'j.isLt) =
        paddedTranscript p x y (L0 + 2) (Fin.last (L0 + 1)) := by
      simp only [paddedTranscript, Fin.snoc_last, hpar1]
      have hlen1 : (pref ++ [bOpp]).length = L0 + 1 := hpref1_len
      -- Transport across `hlen1`
      have harg : ∀ (m : ℕ) (hm : m = L0 + 1) (f : Fin m → Bool),
          (∀ j : Fin m, f j = paddedTranscript p x y (L0 + 1) ⟨j.val, hm ▸ j.isLt⟩) →
          evalPadded p x y party m f = evalPadded p x y party (L0 + 1) (paddedTranscript p x y (L0 + 1)) := by
        intro m hm f hf; subst hm; congr 1; funext j; exact hf j
      exact harg _ hlen1 _ fun j => hpref1_match ⟨j.val, hlen1 ▸ j.isLt⟩
    set bOwn := evalPadded p x y party (pref ++ [bOpp]).length (fun j => (pref ++ [bOpp])[j.val]'j.isLt)
    have hpref2_len : (pref ++ [bOpp, bOwn]).length = L0 + 2 := by simp [hlen]
    have hpref2_match : ∀ (j : Fin (L0 + 2)), (pref ++ [bOpp, bOwn])[j.val]'(by omega) =
        paddedTranscript p x y (L0 + 2) j := by
      intro j
      by_cases hlt : j.val < L0 + 1
      · have hj : j = (⟨j.val, hlt⟩ : Fin (L0 + 1)).castSucc := Fin.ext rfl
        rw [hj, paddedTranscript, Fin.snoc_castSucc]
        have heq_list : pref ++ [bOpp, bOwn] = (pref ++ [bOpp]) ++ [bOwn] := by simp
        rw [List.getElem_of_eq heq_list, List.getElem_append_left (by omega)]
        exact hpref1_match ⟨j.val, hlt⟩
      · have hjeq : j = Fin.last (L0 + 1) := Fin.ext (by simp [Fin.last]; omega)
        subst hjeq
        have heq_list : pref ++ [bOpp, bOwn] = (pref ++ [bOpp]) ++ [bOwn] := by simp
        rw [List.getElem_of_eq heq_list]
        simp [hlen, ← hown_eq]
    have hpar2 : decide ((L0 + 2) % 2 = 1) = !party := by
      cases party <;> simp at hpar ⊢ <;> omega
    -- Split by `bOpp = false` vs `bOpp = true`
    cases hbOpp : bOpp
    · have hbOpp' : evalPadded p x y (!party) pref.length (fun j => pref[j.val]'j.isLt) = false := hbOpp
      have hbOwn_eq : bOwn = evalPadded p x y party (pref ++ [false]).length
          (fun j => (pref ++ [false])[j.val]'j.isLt) := by
        have h : ∀ b, b = false → evalPadded p x y party (pref ++ [b]).length
            (fun j => (pref ++ [b])[j.val]'j.isLt) =
            evalPadded p x y party (pref ++ [false]).length
              (fun j => (pref ++ [false])[j.val]'j.isLt) := by rintro _ rfl; rfl
        exact h bOpp hbOpp
      simp only [hbOpp', ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
        List.drop_zero, List.append_assoc, List.cons_append, List.nil_append,
        List.take_left' (packSpecTree_length _ _ s)]
      have hrec := ih (L0 + 2) (pref ++ [false, evalPadded p x y party (pref ++ [false]).length
        (fun j => (pref ++ [false])[j.val]'j.isLt)])
        (by simpa [hbOpp, hbOwn_eq] using hpref2_len)
        (by intro j; simpa [hbOpp, hbOwn_eq] using hpref2_match j)
        hpar2
      have hlen_eq : L0 + 2 + 2 * s = L0 + 2 * (s + 1) := by omega
      refine ⟨hrec.1.trans hlen_eq, fun j => ?_⟩
      have hj := hrec.2 ⟨j.val, by omega⟩
      have hpad : paddedTranscript p x y (L0 + 2 + 2 * s) ⟨j.val, by omega⟩ =
          paddedTranscript p x y (L0 + 2 * (s + 1)) ⟨j.val, j.isLt⟩ :=
        (paddedTranscript_castLE p x y (show L0 + 2 + 2 * s ≤ L0 + 2 * (s + 1) by omega) ⟨j.val, by omega⟩).symm
      exact hj.trans hpad
    · have hbOpp' : evalPadded p x y (!party) pref.length (fun j => pref[j.val]'j.isLt) = true := hbOpp
      have hbOwn_eq : bOwn = evalPadded p x y party (pref ++ [true]).length
          (fun j => (pref ++ [true])[j.val]'j.isLt) := by
        have h : ∀ b, b = true → evalPadded p x y party (pref ++ [b]).length
            (fun j => (pref ++ [b])[j.val]'j.isLt) =
            evalPadded p x y party (pref ++ [true]).length
              (fun j => (pref ++ [true])[j.val]'j.isLt) := by rintro _ rfl; rfl
        exact h bOpp hbOpp
      simp only [hbOpp', Bool.true_eq_false, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, List.append_assoc, List.cons_append, List.nil_append,
        List.drop_left' (packSpecTree_length _ _ s)]
      have hrec := ih (L0 + 2) (pref ++ [true, evalPadded p x y party (pref ++ [true]).length
        (fun j => (pref ++ [true])[j.val]'j.isLt)])
        (by simpa [hbOpp, hbOwn_eq] using hpref2_len)
        (by intro j; simpa [hbOpp, hbOwn_eq] using hpref2_match j)
        hpar2
      have hlen_eq : L0 + 2 + 2 * s = L0 + 2 * (s + 1) := by omega
      refine ⟨hrec.1.trans hlen_eq, fun j => ?_⟩
      have hj := hrec.2 ⟨j.val, by omega⟩
      have hpad : paddedTranscript p x y (L0 + 2 + 2 * s) ⟨j.val, by omega⟩ =
          paddedTranscript p x y (L0 + 2 * (s + 1)) ⟨j.val, j.isLt⟩ :=
        (paddedTranscript_castLE p x y (show L0 + 2 + 2 * s ≤ L0 + 2 * (s + 1) by omega) ⟨j.val, by omega⟩).symm
      exact hj.trans hpad

/-- Interleave `s + 1` speaker bits with `s` listener evaluations (total `2s + 1` bits)
starting from `pref` (where speaker owns `pref.length`). -/
def interleaveKnown (evalListen : (i : ℕ) → (Fin i → Bool) → Bool) (pref : List Bool) :
    (k : ℕ) → List Bool → List Bool
  | 0, _ => pref
  | 1, bits => pref ++ [bits.getD 0 false]
  | k + 2, bits =>
    let bOwn := bits.getD 0 false
    let pref1 := pref ++ [bOwn]
    let bLis := evalListen pref1.length (fun j => pref1[j.val]'j.isLt)
    interleaveKnown evalListen (pref1 ++ [bLis]) (k + 1) (bits.drop 1)

/-- Extract speaker's `k` known bits starting at offset `start` in `pref` (step 2). -/
def extractSpeakerBits (pref : List Bool) (start : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => pref.getD start false :: extractSpeakerBits pref (start + 2) k

/-- Exact correctness of `interleaveKnown` / `extractSpeakerBits`! -/
private theorem interleaveKnown_extract {X Y : Type*} {T : ℕ}
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) (party : Bool) :
    ∀ (k : ℕ) (L0 : ℕ) (pref full : List Bool),
      1 ≤ k →
      (hlen : pref.length = L0) →
      (hfull : L0 + (2 * k - 1) ≤ full.length) →
      (∀ (j : Fin L0), pref[j.val]'(by omega) = paddedTranscript p x y L0 j) →
      (∀ (j : Fin (L0 + (2 * k - 1))), full[j.val]'(by omega) = paddedTranscript p x y (L0 + (2 * k - 1)) j) →
      decide (L0 % 2 = 1) = party →
      let out := interleaveKnown (evalPadded p x y (!party)) pref k (extractSpeakerBits full L0 k)
      ∃ (hout : out.length = L0 + (2 * k - 1)),
        ∀ (j : Fin (L0 + (2 * k - 1))), out[j.val]'(by omega) = paddedTranscript p x y (L0 + (2 * k - 1)) j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro L0 pref full _ hlen hfull hpref hfull_m hpar
    cases k with
    | zero =>
      -- `k + 1 = 1`: just append `full.getD L0 false`!
      simp only [interleaveKnown, extractSpeakerBits, List.getD_cons_zero]
      have hL0_lt : L0 < full.length := by omega
      have hbit : full.getD L0 false = paddedTranscript p x y (L0 + 1) (Fin.last L0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL0_lt, Option.getD_some]
        exact hfull_m (Fin.last L0)
      refine ⟨by simp [hlen], fun j => ?_⟩
      by_cases hlt : j.val < L0
      · have hj : j = (⟨j.val, hlt⟩ : Fin L0).castSucc := Fin.ext rfl
        rw [hj, paddedTranscript, Fin.snoc_castSucc, List.getElem_append_left (by omega)]
        exact hpref ⟨j.val, hlt⟩
      · have hjeq : j = Fin.last L0 := Fin.ext (by simp [Fin.last]; omega)
        subst hjeq
        simp [hlen, ← hbit]
    | succ k' =>
      -- `k' + 2`: append speaker bit at `L0` and listener bit at `L0 + 1`, then recurse on `k' + 1`!
      simp only [interleaveKnown, extractSpeakerBits, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      have hL0_lt : L0 < full.length := by omega
      have hbit0 : full.getD L0 false = paddedTranscript p x y (L0 + 1) (Fin.last L0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL0_lt, Option.getD_some]
        have h1 := hfull_m ⟨L0, by omega⟩
        have h2 := paddedTranscript_castLE p x y (show L0 + 1 ≤ L0 + (2 * (k' + 2) - 1) by omega) (Fin.last L0)
        simpa using h1.trans h2
      set bOwn := full.getD L0 false
      have hpref1_len : (pref ++ [bOwn]).length = L0 + 1 := by simp [hlen]
      have hpref1_m : ∀ (j : Fin (L0 + 1)), (pref ++ [bOwn])[j.val]'(by omega) =
          paddedTranscript p x y (L0 + 1) j := by
        intro j
        by_cases hlt : j.val < L0
        · have hj : j = (⟨j.val, hlt⟩ : Fin L0).castSucc := Fin.ext rfl
          rw [hj, paddedTranscript, Fin.snoc_castSucc, List.getElem_append_left (by omega)]
          exact hpref ⟨j.val, hlt⟩
        · have hjeq : j = Fin.last L0 := Fin.ext (by simp [Fin.last]; omega)
          subst hjeq
          simp [hlen, ← hbit0]
      have hpar1 : decide ((L0 + 1) % 2 = 1) = !party := by
        cases party <;> simp at hpar ⊢ <;> omega
      have hbit1 : evalPadded p x y (!party) (pref ++ [bOwn]).length
          (fun j => (pref ++ [bOwn])[j.val]'j.isLt) =
          paddedTranscript p x y (L0 + 2) (Fin.last (L0 + 1)) := by
        simp only [paddedTranscript, Fin.snoc_last, hpar1]
        have harg : ∀ (m : ℕ) (hm : m = L0 + 1) (f : Fin m → Bool),
            (∀ j : Fin m, f j = paddedTranscript p x y (L0 + 1) ⟨j.val, hm ▸ j.isLt⟩) →
            evalPadded p x y (!party) m f =
              evalPadded p x y (!party) (L0 + 1) (paddedTranscript p x y (L0 + 1)) := by
          intro m hm f hf; subst hm; congr 1; funext j; exact hf j
        exact harg _ hpref1_len _ fun j => hpref1_m ⟨j.val, hpref1_len ▸ j.isLt⟩
      set bLis := evalPadded p x y (!party) (pref ++ [bOwn]).length (fun j => (pref ++ [bOwn])[j.val]'j.isLt)
      have hpref2_len : ((pref ++ [bOwn]) ++ [bLis]).length = L0 + 2 := by simp [hlen]
      have hpref2_m : ∀ (j : Fin (L0 + 2)), ((pref ++ [bOwn]) ++ [bLis])[j.val]'(by omega) =
          paddedTranscript p x y (L0 + 2) j := by
        intro j
        by_cases hlt : j.val < L0 + 1
        · have hj : j = (⟨j.val, hlt⟩ : Fin (L0 + 1)).castSucc := Fin.ext rfl
          rw [hj, paddedTranscript, Fin.snoc_castSucc, List.getElem_append_left (by omega)]
          exact hpref1_m ⟨j.val, hlt⟩
        · have hjeq : j = Fin.last (L0 + 1) := Fin.ext (by simp [Fin.last]; omega)
          subst hjeq
          simp [hlen, ← hbit1]
      have hpar2 : decide ((L0 + 2) % 2 = 1) = party := by
        cases party <;> simp at hpar ⊢ <;> omega
      have hrec := ih (L0 + 2) ((pref ++ [bOwn]) ++ [bLis]) full (by omega) hpref2_len (by omega)
        hpref2_m
        (by
          intro j
          have heq_len : L0 + 2 + (2 * (k' + 1) - 1) = L0 + (2 * (k' + 2) - 1) := by omega
          have h1 := hfull_m ⟨j.val, by omega⟩
          have hpad : ∀ m₁ m₂ (h : m₁ = m₂) (j : Fin m₁),
              paddedTranscript p x y m₂ ⟨j.val, h ▸ j.isLt⟩ = paddedTranscript p x y m₁ j :=
            fun m₁ m₂ h j => by subst h; rfl
          exact h1.trans (hpad _ _ heq_len j))
        hpar2
      have hlen_eq : L0 + 2 + (2 * (k' + 1) - 1) = L0 + (2 * (k' + 2) - 1) := by omega
      have hpad : ∀ m₁ m₂ (h : m₁ = m₂) (j : Fin m₂),
          paddedTranscript p x y m₁ ⟨j.val, h.symm ▸ j.isLt⟩ = paddedTranscript p x y m₂ j :=
        fun m₁ m₂ h j => by subst h; rfl
      exact ⟨hrec.1.trans hlen_eq, fun j => (hrec.2 ⟨j.val, hlen_eq.symm ▸ j.isLt⟩).trans (hpad _ _ hlen_eq j)⟩

/-- Block-level alternating-bit protocol state machine for fixed `s`, generator `G : Fin b → NonzeroVec (specK s)`,
and total number of blocks `Nblocks` (`N = b * Nblocks` slots). -/
def packEpochMsg (s : ℕ) (party : Bool) (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool)
    (st : SpecLocal) : Fin (specK s) → Bool :=
  let payload : List Bool :=
    if party = false then
      -- Alice sends epoch `2 * st.epoch + 1`
      if st.epoch = 0 then
        -- `e = 1`: `B_1` + `s` zeros + `s`-level spec tree from `[B_1]`
        (st.pref.getD 0 false :: List.replicate s false) ++ packSpecTree evalOwn st.pref s
      else
        -- `e = 2 * st.epoch + 1 ≥ 3`: `s + 1` known bits from `D(2*st.epoch - 1)` + `s`-level spec tree from `D(2*st.epoch)`
        extractSpeakerBits st.pref (epochDepth s (2 * st.epoch - 1)) (s + 1) ++
          packSpecTree evalOwn st.pref s
    else
      -- Bob sends epoch `2 * st.epoch` (or `0` if `st.epoch = 0`)
      if st.epoch = 0 then List.replicate (specK s - 1) false
      else
        let startIdx := if st.epoch = 1 then 1 else epochDepth s (2 * st.epoch - 2)
        extractSpeakerBits st.pref startIdx (s + 1) ++
          packSpecTree evalOwn st.pref s
  let tag : Bool := decide (st.epoch % 2 = 1)
  fun i => if i.val + 1 = specK s then tag else payload.getD i.val false

/-- Receive a decoded `Fin (specK s) → Bool` message at a party. -/
def recvEpochMsg (s : ℕ) (party : Bool) (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool)
    (st : SpecLocal) (dec : Option (Fin (specK s) → Bool)) : SpecLocal :=
  match dec with
  | none => st
  | some msg =>
    let tag := msg ⟨specK s - 1, by have := specK_ge_one s; omega⟩
    let expectedTag := if party = false then decide ((st.epoch + 1) % 2 = 1) else decide (st.epoch % 2 = 1)
    if tag ≠ expectedTag then st
    else
      let knownBits := List.ofFn (fun i : Fin (s + 1) => msg ⟨i.val, by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega⟩)
      let treeBits := List.ofFn (fun i : Fin (2 ^ (s + 1) - 2) =>
        msg ⟨(s + 1) + i.val, by
          unfold specK
          have h2 : 2 ≤ 2 ^ (s + 1) := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ s + 1 by omega)
            simpa using this
          omega⟩)
      if party = true ∧ st.epoch = 0 then
        -- Bob receives epoch `1` (`B_1` + `s`-level spec tree from `[B_1]`)
        let pref1 := [knownBits.getD 0 false]
        let pref2 := unpackSpecTree evalOwn pref1 s treeBits
        let nextBit := evalOwn pref2.length (fun j => pref2[j.val]'j.isLt)
        { epoch := 1, pref := pref2 ++ [nextBit] }
      else
        let prefMid := interleaveKnown evalOwn st.pref (s + 1) knownBits
        let pref2 := unpackSpecTree evalOwn prefMid s treeBits
        let nextBit := evalOwn pref2.length (fun j => pref2[j.val]'j.isLt)
        { epoch := st.epoch + 1, pref := pref2 ++ [nextBit] }

/-- Initial local state of Alice (`epoch = 0`, `[B_1]`) and Bob (`epoch = 0`, `[]`). -/
def specInit (party : Bool) (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool) : SpecLocal :=
  if party = false then { epoch := 0, pref := [evalOwn 0 Fin.elim0] }
  else { epoch := 0, pref := [] }

/-- Block-level alternating schedule: block `r` (`0 ≤ r < Nblocks`) has speaker `decide (r % 2 = 1)`. -/
def blockAltSchedule (b Nblocks : ℕ) : Fin (b * Nblocks) → Bool :=
  fun t => decide ((t.val / b) % 2 = 1)

/-- Run `SpecLocal` across `r` completed blocks from the party's received history `hist`. -/
noncomputable def specRunBlocks (s b : ℕ) (G : Fin b → NonzeroVec (specK s))
    (party : Bool) (evalOwn : (i : ℕ) → (Fin i → Bool) → Bool) :
    (r : ℕ) → (Fin (b * r) → Option Bool) → SpecLocal
  | 0, _ => specInit party evalOwn
  | r + 1, hist =>
    let prev := specRunBlocks s b G party evalOwn r (fun i => hist ⟨i.val, by nlinarith [i.isLt]⟩)
    if decide (r % 2 = 1) = party then prev
    else
      let blkObs : Fin b → Option Bool := fun j => hist ⟨b * r + j.val, by nlinarith [j.isLt]⟩
      recvEpochMsg s party evalOwn prev (linearDecode G blkObs)

/-- Deterministic `OrderedStrategy` for any `AlternatingProtocol X Y T` using `Nblocks` blocks of length `b`. -/
noncomputable def specStrategy {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (s b Nblocks : ℕ) (hb : 0 < b) (G : Fin b → NonzeroVec (specK s)) :
    OrderedStrategy X Y T (b * Nblocks) where
  schedule := blockAltSchedule b Nblocks
  alice t x hist :=
    let r := t.val / b
    let j : Fin b := ⟨t.val % b, Nat.mod_lt _ hb⟩
    let prevHist : Fin (b * r) → Option Bool := fun i =>
      hist ⟨i.val, lt_of_lt_of_le i.isLt (by
        dsimp only [r]; exact Nat.mul_div_le t.val b)⟩
    let st := specRunBlocks s b G false (evalPaddedAlice p x) r prevHist
    linearEncode G (packEpochMsg s false (evalPaddedAlice p x) st) j
  bob t y hist :=
    let r := t.val / b
    let j : Fin b := ⟨t.val % b, Nat.mod_lt _ hb⟩
    let prevHist : Fin (b * r) → Option Bool := fun i =>
      hist ⟨i.val, lt_of_lt_of_le i.isLt (by
        dsimp only [r]; exact Nat.mul_div_le t.val b)⟩
    let st := specRunBlocks s b G true (evalPaddedBob p y) r prevHist
    linearEncode G (packEpochMsg s true (evalPaddedBob p y) st) j
  decodeAlice x hist :=
    let st := specRunBlocks s b G false (evalPaddedAlice p x) Nblocks hist
    fun i => st.pref.getD i.val false
  decodeBob y hist :=
    let st := specRunBlocks s b G true (evalPaddedBob p y) Nblocks hist
    fun i => st.pref.getD i.val false

/-- Helper: `l.getD i d = l[i]` when `i < l.length`. -/
private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Block-level erasure success indicator: block `r` succeeds iff the unerased columns of `G`
on slots `[b*r, b*(r+1))` span `F_2^(specK s)`. -/
noncomputable def blockSucc {s b Nblocks : ℕ} (G : Fin b → NonzeroVec (specK s))
    (e : Fin (b * Nblocks) → Bool) (r : Fin Nblocks) : Bool :=
  decide (spansAfterErasure G (fun j : Fin b => e ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩))

/-- Purely combinatorial epoch counter depending ONLY on `G` and `e` (never on `(p, x, y)`!). -/
def epochAcc {Nblocks : ℕ} (succ : Fin Nblocks → Bool) : (r : ℕ) → r ≤ Nblocks → ℕ
  | 0, _ => 0
  | r + 1, hr =>
    let a := epochAcc succ r (Nat.le_of_succ_le hr)
    if r % 2 = a % 2 ∧ succ ⟨r, hr⟩ = true then a + 1 else a

set_option maxHeartbeats 800000 in
/-- Exact synchronization invariant for `specStrategy`: after `r` blocks,
`eA = a / 2`, `eB = (a + 1) / 2`, and both parties hold the exact padded prefix of length
`epochDepth s (2 * eA)` (Alice, or `1` when `eA = 0`) and `epochDepth s (2 * eB - 1)` (Bob, or `0` when `eB = 0`). -/
private theorem spec_epoch_invariant {X Y : Type*} {T s b Nblocks : ℕ}
    (p : AlternatingProtocol X Y T) (hb : 0 < b) (G : Fin b → NonzeroVec (specK s))
    (x : X) (y : Y) (e : Fin (b * Nblocks) → Bool) :
    let strat := specStrategy p s b Nblocks hb G
    let succ := blockSucc G e
    ∀ (r : ℕ) (hr : r ≤ Nblocks),
      let a := epochAcc succ r hr
      let obs := strat.run x y e (b * r) (Nat.mul_le_mul_left b hr)
      let stA := specRunBlocks s b G false (evalPaddedAlice p x) r
        (heard strat.schedule false (Nat.mul_le_mul_left b hr) obs)
      let stB := specRunBlocks s b G true (evalPaddedBob p y) r
        (heard strat.schedule true (Nat.mul_le_mul_left b hr) obs)
      let lenA := if stA.epoch = 0 then 1 else epochDepth s (2 * stA.epoch)
      let lenB := if stB.epoch = 0 then 0 else epochDepth s (2 * stB.epoch - 1)
      stA.epoch = a / 2 ∧ stB.epoch = (a + 1) / 2 ∧
      (∃ hlenA : stA.pref.length = lenA,
        ∀ j : Fin lenA, stA.pref[j.val]'(hlenA.symm ▸ j.isLt) = paddedTranscript p x y lenA j) ∧
      (∃ hlenB : stB.pref.length = lenB,
        ∀ j : Fin lenB, stB.pref[j.val]'(hlenB.symm ▸ j.isLt) = paddedTranscript p x y lenB j) := by
  intro strat succ r
  induction r with
  | zero =>
    intro _
    dsimp only [epochAcc, specRunBlocks, specInit]
    refine ⟨rfl, rfl, ⟨rfl, fun j => ?_⟩, ⟨rfl, fun j => Fin.elim0 j⟩⟩
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
    subst hj
    simp [paddedTranscript, evalPadded, evalPaddedAlice, Fin.snoc]
  | succ r ih =>
    intro hr
    have hr' : r ≤ Nblocks := Nat.le_of_succ_le hr
    obtain ⟨heA, heB, ⟨hlenA, hmA⟩, ⟨hlenB, hmB⟩⟩ := ih hr'
    set a := epochAcc succ r hr'
    set obsPrev := strat.run x y e (b * r) (Nat.mul_le_mul_left b hr')
    set obsCurr := strat.run x y e (b * (r + 1)) (Nat.mul_le_mul_left b hr)
    set stA0 := specRunBlocks s b G false (evalPaddedAlice p x) r
      (heard strat.schedule false (Nat.mul_le_mul_left b hr') obsPrev)
    set stB0 := specRunBlocks s b G true (evalPaddedBob p y) r
      (heard strat.schedule true (Nat.mul_le_mul_left b hr') obsPrev)
    have cast_match : ∀ {L1 L2 : ℕ} {l : List Bool} (hL : L1 = L2) (hl : l.length = L1),
        (∀ j : Fin L1, l[j.val]'(hl.symm ▸ j.isLt) = paddedTranscript p x y L1 j) →
        ∀ j : Fin L2, l[j.val]'(by omega) = paddedTranscript p x y L2 j := by
      rintro L1 L2 l rfl hl hm j; exact hm j
    have mk_match : ∀ {L1 L2 : ℕ} {l : List Bool} (hL : L1 = L2) (hl : l.length = L1),
        (∀ j : Fin L1, l[j.val]'(hl.symm ▸ j.isLt) = paddedTranscript p x y L1 j) →
        ∃ (hl2 : l.length = L2), ∀ j : Fin L2, l[j.val]'(hl2.symm ▸ j.isLt) = paddedTranscript p x y L2 j := by
      rintro L1 L2 l rfl hl hm; exact ⟨hl, hm⟩
    -- Every slot `b*r + j` in block `r` has speaker `decide (r % 2 = 1)` and sends `linearEncode G msg j`!
    have hprevA : (fun i : Fin (b * r) =>
        heard strat.schedule false (Nat.mul_le_mul_left b hr) obsCurr ⟨i.val, by nlinarith [i.isLt]⟩) =
        heard strat.schedule false (Nat.mul_le_mul_left b hr') obsPrev := by
      funext i; simp only [heard, obsCurr, obsPrev]
      have hcast : Fin.castLE (Nat.mul_le_mul_left b hr) ⟨i.val, by nlinarith [i.isLt]⟩ =
          Fin.castLE (Nat.mul_le_mul_left b hr') i := Fin.ext rfl
      rw [hcast]
      have hrun := strat.run_castLE x y e (Nat.mul_le_mul_left b (Nat.le_succ r))
        (Nat.mul_le_mul_left b hr) i
      exact congrArg (fun o => if strat.schedule (Fin.castLE (Nat.mul_le_mul_left b hr') i) = false then none else o) hrun
    have hprevB : (fun i : Fin (b * r) =>
        heard strat.schedule true (Nat.mul_le_mul_left b hr) obsCurr ⟨i.val, by nlinarith [i.isLt]⟩) =
        heard strat.schedule true (Nat.mul_le_mul_left b hr') obsPrev := by
      funext i; simp only [heard, obsCurr, obsPrev]
      have hcast : Fin.castLE (Nat.mul_le_mul_left b hr) ⟨i.val, by nlinarith [i.isLt]⟩ =
          Fin.castLE (Nat.mul_le_mul_left b hr') i := Fin.ext rfl
      rw [hcast]
      have hrun := strat.run_castLE x y e (Nat.mul_le_mul_left b (Nat.le_succ r))
        (Nat.mul_le_mul_left b hr) i
      exact congrArg (fun o => if strat.schedule (Fin.castLE (Nat.mul_le_mul_left b hr') i) = true then none else o) hrun
    have hslot_obs (j : Fin b) :
        let idx : Fin (b * Nblocks) := ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩
        obsCurr ⟨b * r + j.val, by nlinarith [j.isLt]⟩ =
          if e idx then none else
            some (if r % 2 = 0 then
              linearEncode G (packEpochMsg s false (evalPaddedAlice p x) stA0) j
            else
              linearEncode G (packEpochMsg s true (evalPaddedBob p y) stB0) j) := by
      intro idx
      have hdiv : (b * r + j.val) / b = r := by
        rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (b * r + j.val) % b = j.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hrun_step : obsCurr ⟨b * r + j.val, by nlinarith [j.isLt]⟩ =
          strat.run x y e (b * r + j.val + 1) (by nlinarith [hr, j.isLt]) (Fin.last (b * r + j.val)) := by
        have h := strat.run_castLE x y e (show b * r + j.val + 1 ≤ b * (r + 1) by nlinarith [j.isLt])
          (Nat.mul_le_mul_left b hr) (Fin.last (b * r + j.val))
        exact h
      have hlast := strat.run_last x y e idx
      change strat.run x y e (b * r + j.val + 1) (by nlinarith [hr, j.isLt]) (Fin.last (b * r + j.val)) = _ at hlast
      rw [hrun_step, hlast]
      by_cases he : e idx = true
      · simp [he]
      · simp only [he, ↓reduceIte]
        congr 1
        unfold OrderedStrategy.send
        by_cases hre : r % 2 = 0
        · have hsch : strat.schedule idx = false := by
            simp [strat, specStrategy, blockAltSchedule, idx, hdiv, hre]
          rw [hsch]
          simp only [Bool.false_eq_true, ↓reduceIte, hre]
          dsimp only [strat, specStrategy, idx]
          have hj_eq : (⟨(b * r + j.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = j := Fin.ext hmod
          simp only [hj_eq]
          congr 1
          apply congrArg (fun st => linearEncode G (packEpochMsg s false (evalPaddedAlice p x) st) j)
          dsimp only [stA0]
          have hfn : ∀ (r' : ℕ) (hr_eq : r' = r) (f : Fin (b * r') → Option Bool) (g : Fin (b * r) → Option Bool),
              (∀ i : Fin (b * r), f ⟨i.val, by subst hr_eq; exact i.isLt⟩ = g i) →
              specRunBlocks s b G false (evalPaddedAlice p x) r' f =
              specRunBlocks s b G false (evalPaddedAlice p x) r g := by
            rintro _ rfl f g hfg; congr 1; funext i; exact hfg i
          apply hfn _ hdiv
          intro i
          simp only [heard, obsPrev]
          have hcast : Fin.castLE (Nat.le_of_lt idx.isLt) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
              Fin.castLE (Nat.mul_le_mul_left b hr') i := Fin.ext rfl
          rw [hcast]
          have hrun := strat.run_castLE x y e (show b * r ≤ b * r + j.val by omega)
            (Nat.le_of_lt idx.isLt) i
          exact congrArg (fun o => if strat.schedule (Fin.castLE (Nat.mul_le_mul_left b hr') i) = false then none else o) hrun
        · have hro : r % 2 = 1 := by omega
          have hsch : strat.schedule idx = true := by
            simp [strat, specStrategy, blockAltSchedule, idx, hdiv, hro]
          rw [hsch]
          simp only [↓reduceIte, hre]
          dsimp only [strat, specStrategy, idx]
          have hj_eq : (⟨(b * r + j.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = j := Fin.ext hmod
          simp only [hj_eq]
          congr 1
          apply congrArg (fun st => linearEncode G (packEpochMsg s true (evalPaddedBob p y) st) j)
          dsimp only [stB0]
          have hfn : ∀ (r' : ℕ) (hr_eq : r' = r) (f : Fin (b * r') → Option Bool) (g : Fin (b * r) → Option Bool),
              (∀ i : Fin (b * r), f ⟨i.val, by subst hr_eq; exact i.isLt⟩ = g i) →
              specRunBlocks s b G true (evalPaddedBob p y) r' f =
              specRunBlocks s b G true (evalPaddedBob p y) r g := by
            rintro _ rfl f g hfg; congr 1; funext i; exact hfg i
          apply hfn _ hdiv
          intro i
          simp only [heard, obsPrev]
          have hcast : Fin.castLE (Nat.le_of_lt idx.isLt) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
              Fin.castLE (Nat.mul_le_mul_left b hr') i := Fin.ext rfl
          rw [hcast]
          have hrun := strat.run_castLE x y e (show b * r ≤ b * r + j.val by omega)
            (Nat.le_of_lt idx.isLt) i
          exact congrArg (fun o => if strat.schedule (Fin.castLE (Nat.mul_le_mul_left b hr') i) = true then none else o) hrun
    -- Helper: extracting `knownBits` and `treeBits` from `packEpochMsg`
    have hpack_len_tree : (packSpecTree (evalPaddedAlice p x) stA0.pref s).length = 2 ^ (s + 1) - 2 :=
      packSpecTree_length _ _ s
    have hpack_len_treeB : (packSpecTree (evalPaddedBob p y) stB0.pref s).length = 2 ^ (s + 1) - 2 :=
      packSpecTree_length _ _ s
    have hextract_len : ∀ (L : List Bool) (st0 k : ℕ), (extractSpeakerBits L st0 k).length = k := by
      intro L st0 k; induction k generalizing st0 with
      | zero => rfl
      | succ k ihk => simp [extractSpeakerBits, ihk]
    -- Split by speaker of block `r`: Alice (`r % 2 = 0`) vs Bob (`r % 2 = 1`)
    by_cases hre : r % 2 = 0
    · -- Alice speaks in block `r`; Bob decodes
      have hdec_r : decide (r % 2 = 1) = false := by simp [hre]
      have hstA1 : specRunBlocks s b G false (evalPaddedAlice p x) (r + 1)
          (heard strat.schedule false (Nat.mul_le_mul_left b hr) obsCurr) = stA0 := by
        simp [specRunBlocks, hprevA, hdec_r, stA0]
      have hblkB : (fun j : Fin b =>
          heard strat.schedule true (Nat.mul_le_mul_left b hr) obsCurr ⟨b * r + j.val, by nlinarith [j.isLt]⟩) =
          fun j => if e ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩ then none else
            some (linearEncode G (packEpochMsg s false (evalPaddedAlice p x) stA0) j) := by
        funext j
        have hdiv : (b * r + j.val) / b = r := by
          rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]
        have hsch : strat.schedule ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩ = false := by
          simp [strat, specStrategy, blockAltSchedule, hdiv, hre]
        simp only [heard, Fin.castLE_mk, hsch, Bool.false_eq_true, ↓reduceIte, hslot_obs j, hre]
      have hstB1 : specRunBlocks s b G true (evalPaddedBob p y) (r + 1)
          (heard strat.schedule true (Nat.mul_le_mul_left b hr) obsCurr) =
          recvEpochMsg s true (evalPaddedBob p y) stB0
            (if succ ⟨r, hr⟩ = true then some (packEpochMsg s false (evalPaddedAlice p x) stA0) else none) := by
        simp only [specRunBlocks, hprevB, hdec_r, Bool.false_eq_true, ↓reduceIte, hblkB, stB0]
        rw [linearDecode_spec]
        simp [succ, blockSucc]
      dsimp only
      rw [hstA1, hstB1]
      by_cases hadv : r % 2 = a % 2 ∧ succ ⟨r, hr⟩ = true
      · -- Alice's epoch is accepted by Bob!
        have ha_even : a % 2 = 0 := by omega
        have heq_ep : stA0.epoch = stB0.epoch := by omega
        have hacc_eq : epochAcc succ (r + 1) hr = a + 1 := by
          conv_lhs => unfold epochAcc; dsimp only
          simp [a, hadv]
        rw [hacc_eq]
        have htag_eq : packEpochMsg s false (evalPaddedAlice p x) stA0
            ⟨specK s - 1, by have := specK_ge_one s; omega⟩ = decide (stB0.epoch % 2 = 1) := by
          simp only [packEpochMsg, heq_ep]
          have : specK s - 1 + 1 = specK s := by have := specK_ge_one s; omega
          simp [this]
        by_cases he0 : stB0.epoch = 0
        · -- `e = 1`: Bob receives `[B_1]` + `s`-level spec tree from `[B_1]`!
          have heA0 : stA0.epoch = 0 := by omega
          have hknown0 : (List.ofFn fun i : Fin (s + 1) =>
              packEpochMsg s false (evalPaddedAlice p x) stA0 ⟨i.val, by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega⟩).getD 0 false =
              stA0.pref.getD 0 false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_succ, ↓reduceDIte,
              Option.getD_some, packEpochMsg, heA0, ↓reduceIte]
            have hne : ¬ (0 + 1 = specK s) := by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega
            simp [hne]
          have htree_eq : (List.ofFn fun i : Fin (2 ^ (s + 1) - 2) =>
              packEpochMsg s false (evalPaddedAlice p x) stA0 ⟨s + 1 + i.val, by unfold specK; have h2 : 2 ≤ 2 ^ (s + 1) := by { simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le s)) }; omega⟩) =
              packSpecTree (evalPaddedAlice p x) stA0.pref s := by
            apply List.ext_getElem
            · simp [hpack_len_tree]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn, packEpochMsg, heA0, ↓reduceIte]
              have hne : ¬ (s + 1 + i + 1 = specK s) := by unfold specK; omega
              simp only [hne, ↓reduceIte]
              have hlen_pre : (stA0.pref.getD 0 false :: List.replicate s false).length = s + 1 := by simp
              rw [list_getD_eq_getElem _ _ _ (by simp [hpack_len_tree]; omega),
                List.getElem_append_right (by omega)]
              simp
          have hpref1_eq : [stA0.pref.getD 0 false] = stA0.pref := by
            have hl1 : stA0.pref.length = 1 := by simpa [heA0] using hlenA
            cases hp : stA0.pref with
            | nil => simp [hp] at hl1
            | cons b0 tl =>
              cases tl with
              | nil => simp
              | cons _ _ => simp [hp] at hl1
          have hunp := unpackSpecTree_packSpecTree p x y false s 1 stA0.pref
            (by simpa [heA0] using hlenA)
            (cast_match (by simp [heA0]) hlenA hmA) (by decide)
          have hA_eval : evalPaddedAlice p x = evalPadded p x y false := rfl
          have hB_eval : evalPaddedBob p y = evalPadded p x y true := rfl
          set pref2 := unpackSpecTree (evalPadded p x y true) stA0.pref s (packSpecTree (evalPadded p x y false) stA0.pref s)
          have hstB_eq : recvEpochMsg s true (evalPaddedBob p y) stB0
              (if succ ⟨r, hr⟩ = true then some (packEpochMsg s false (evalPaddedAlice p x) stA0) else none) =
              { epoch := 1, pref := pref2 ++ [evalPadded p x y true pref2.length (fun j => pref2[j.val]'j.isLt)] } := by
            simp only [hadv.2, ↓reduceIte, recvEpochMsg, Bool.true_eq_false, htag_eq, ne_eq, not_true_eq_false,
              he0, and_self]
            have hmk : ∀ (l1 l2 : List Bool), l1 = l2 →
                ({ epoch := 1, pref := l1 ++ [evalPaddedBob p y l1.length (fun j => l1[j.val]'j.isLt)] } : SpecLocal) =
                { epoch := 1, pref := l2 ++ [evalPadded p x y true l2.length (fun j => l2[j.val]'j.isLt)] } := by
              rintro l1 l2 rfl; rfl
            exact hmk _ _ (by rw [hknown0, hpref1_eq, htree_eq]; rfl)
          rw [hstB_eq]
          dsimp only
          have hlen2 : pref2.length = 1 + 2 * s := hunp.1
          have hm2 : ∀ j : Fin (1 + 2 * s), pref2[j.val]'(by omega) = paddedTranscript p x y (1 + 2 * s) j := hunp.2
          have hD1 : epochDepth s (2 * 1 - 1) = 1 + 2 * s + 1 := by unfold epochDepth specAdv; simp; omega
          refine ⟨by omega, by omega, ⟨hlenA, hmA⟩, mk_match
            (show epochDepth s (2 * 1 - 1) = (if (1 : ℕ) = 0 then 0 else epochDepth s (2 * 1 - 1)) by simp)
            (by simp [hD1, hlen2]) fun j => ?_⟩
          by_cases hlt : j.val < 1 + 2 * s
          · rw [List.getElem_append_left (by omega)]
            have := hm2 ⟨j.val, hlt⟩
            have hcast := paddedTranscript_castLE p x y (show 1 + 2 * s ≤ epochDepth s (2 * 1 - 1) by omega) ⟨j.val, hlt⟩
            exact this.trans hcast.symm
          · have hjeq : j.val = 1 + 2 * s := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hlen2, hjeq, Nat.sub_self, List.getElem_cons_zero]
            have htr : paddedTranscript p x y (epochDepth s (2 * 1 - 1)) j =
                evalPadded p x y true (1 + 2 * s) (paddedTranscript p x y (1 + 2 * s)) := by
              have h1 : j = Fin.castLE (show 1 + 2 * s + 1 ≤ epochDepth s (2 * 1 - 1) by omega) (Fin.last (1 + 2 * s)) :=
                Fin.ext (by simp [hjeq])
              rw [h1]
              have h2 := paddedTranscript_castLE p x y (show 1 + 2 * s + 1 ≤ epochDepth s (2 * 1 - 1) by omega) (Fin.last (1 + 2 * s))
              simpa [paddedTranscript, Fin.snoc_last] using h2
            rw [htr]
            have harg : ∀ (m : ℕ) (hm : m = 1 + 2 * s) (f : Fin m → Bool),
                (∀ i : Fin m, f i = paddedTranscript p x y (1 + 2 * s) ⟨i.val, hm ▸ i.isLt⟩) →
                evalPadded p x y true m f = evalPadded p x y true (1 + 2 * s) (paddedTranscript p x y (1 + 2 * s)) := by
              intro m hm f hf; subst hm; congr 1; funext i; exact hf i
            exact harg _ hlen2 _ fun i => hm2 ⟨i.val, hlen2 ▸ i.isLt⟩
        · -- `e = 2 * stB0.epoch + 1 ≥ 3`: interleave `s + 1` known bits + `s`-level spec tree!
          have heA_ne0 : stA0.epoch ≠ 0 := by omega
          have hknown_eq : (List.ofFn fun i : Fin (s + 1) =>
              packEpochMsg s false (evalPaddedAlice p x) stA0 ⟨i.val, by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega⟩) =
              extractSpeakerBits stA0.pref (epochDepth s (2 * stA0.epoch - 1)) (s + 1) := by
            apply List.ext_getElem
            · simp [hextract_len]
            · intro i hi1 hi2
              simp only [List.length_ofFn] at hi1
              simp only [List.getElem_ofFn, packEpochMsg, heA_ne0, ↓reduceIte]
              have hne : ¬ (i + 1 = specK s) := by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega
              simp only [hne, ↓reduceIte]
              rw [list_getD_eq_getElem _ _ _ (by simp [hextract_len]; omega),
                List.getElem_append_left (by simp [hextract_len]; omega)]
          have htree_eq : (List.ofFn fun i : Fin (2 ^ (s + 1) - 2) =>
              packEpochMsg s false (evalPaddedAlice p x) stA0 ⟨s + 1 + i.val, by unfold specK; have h2 : 2 ≤ 2 ^ (s + 1) := by { simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le s)) }; omega⟩) =
              packSpecTree (evalPaddedAlice p x) stA0.pref s := by
            apply List.ext_getElem
            · simp [hpack_len_tree]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn, packEpochMsg, heA_ne0, ↓reduceIte]
              have hne : ¬ (s + 1 + i + 1 = specK s) := by unfold specK; omega
              simp only [hne, ↓reduceIte]
              rw [list_getD_eq_getElem _ _ _ (by simp [hextract_len, hpack_len_tree]; omega),
                List.getElem_append_right (by simp [hextract_len])]
              simp [hextract_len]
          have hA_eval : evalPaddedAlice p x = evalPadded p x y false := rfl
          have hB_eval : evalPaddedBob p y = evalPadded p x y true := rfl
          set L0 := epochDepth s (2 * stB0.epoch - 1)
          have hL0_eq : epochDepth s (2 * stA0.epoch - 1) = L0 := by rw [heq_ep]
          have hL0_even : decide (L0 % 2 = 1) = false := by
            have h1 : L0 = (2 * stB0.epoch - 1) * (2 * s + 1) + 1 := by
              unfold L0 epochDepth specAdv; simp [show 2 * stB0.epoch - 1 ≠ 0 by omega]
            have hmod1 : (2 * stB0.epoch - 1) % 2 = 1 := by omega
            have hmod2 : (2 * s + 1) % 2 = 1 := by omega
            have h2 : L0 % 2 = 0 := by rw [h1, Nat.add_mod, Nat.mul_mod, hmod1, hmod2]
            simp [h2]
          have hLA_eq : epochDepth s (2 * stA0.epoch) = L0 + (2 * (s + 1) - 1) := by
            unfold L0 epochDepth specAdv
            simp [show 2 * stA0.epoch ≠ 0 by omega, show 2 * stB0.epoch - 1 ≠ 0 by omega]
            have : 2 * stA0.epoch = (2 * stB0.epoch - 1) + 1 := by omega
            rw [this]; ring_nf; omega
          have hlenA' : stA0.pref.length = epochDepth s (2 * stA0.epoch) := by simpa [heA_ne0] using hlenA
          have hlenB' : stB0.pref.length = L0 := by simpa [he0] using hlenB
          have hmA' := cast_match (show (if stA0.epoch = 0 then 1 else epochDepth s (2 * stA0.epoch)) =
              epochDepth s (2 * stA0.epoch) by simp [heA_ne0]) hlenA hmA
          have hmA'' := cast_match (show (if stA0.epoch = 0 then 1 else epochDepth s (2 * stA0.epoch)) =
              L0 + (2 * (s + 1) - 1) by simp [heA_ne0, hLA_eq]) hlenA hmA
          have hmB' := cast_match (show (if stB0.epoch = 0 then 0 else epochDepth s (2 * stB0.epoch - 1)) =
              L0 by simp [he0, L0]) hlenB hmB
          obtain ⟨hhint_len, hhint_eq⟩ := interleaveKnown_extract p x y false (s + 1) L0 stB0.pref stA0.pref (by omega)
            hlenB' (by omega) hmB' hmA'' hL0_even
          have hmid_eq_A : interleaveKnown (evalPadded p x y true) stB0.pref (s + 1)
              (extractSpeakerBits stA0.pref L0 (s + 1)) = stA0.pref := by
            apply List.ext_getElem
            · exact hhint_len.trans (by omega)
            · intro i hi1 hi2
              have h1 := hhint_eq ⟨i, by omega⟩
              have h2 := hmA'' ⟨i, by omega⟩
              exact h1.trans h2.symm
          have hLA_odd : decide ((epochDepth s (2 * stA0.epoch)) % 2 = 1) = true := by
            have h1 : epochDepth s (2 * stA0.epoch) = (2 * stA0.epoch) * (2 * s + 1) + 1 := by
              unfold epochDepth specAdv; simp [show 2 * stA0.epoch ≠ 0 by omega]
            have hmod1 : (2 * stA0.epoch) % 2 = 0 := by omega
            have h2 : epochDepth s (2 * stA0.epoch) % 2 = 1 := by rw [h1, Nat.add_mod, Nat.mul_mod, hmod1]; simp
            simp [h2]
          have hunp := unpackSpecTree_packSpecTree p x y false s (epochDepth s (2 * stA0.epoch)) stA0.pref
            hlenA' hmA' hLA_odd
          set pref2 := unpackSpecTree (evalPadded p x y true) stA0.pref s (packSpecTree (evalPadded p x y false) stA0.pref s)
          have hstB_eq : recvEpochMsg s true (evalPaddedBob p y) stB0
              (if succ ⟨r, hr⟩ = true then some (packEpochMsg s false (evalPaddedAlice p x) stA0) else none) =
              { epoch := stB0.epoch + 1, pref := pref2 ++ [evalPadded p x y true pref2.length (fun j => pref2[j.val]'j.isLt)] } := by
            simp only [hadv.2, ↓reduceIte, recvEpochMsg, Bool.true_eq_false, htag_eq, ne_eq, not_true_eq_false,
              he0, and_false]
            have hmk : ∀ (l1 l2 : List Bool), l1 = l2 →
                ({ epoch := stB0.epoch + 1, pref := l1 ++ [evalPaddedBob p y l1.length (fun j => l1[j.val]'j.isLt)] } : SpecLocal) =
                { epoch := stB0.epoch + 1, pref := l2 ++ [evalPadded p x y true l2.length (fun j => l2[j.val]'j.isLt)] } := by
              rintro l1 l2 rfl; rfl
            exact hmk _ _ (by rw [hknown_eq, htree_eq, hL0_eq, hB_eval, hmid_eq_A]; rfl)
          rw [hstB_eq]
          dsimp only
          have hlen2 : pref2.length = epochDepth s (2 * stA0.epoch) + 2 * s := hunp.1
          have hm2 : ∀ j : Fin (epochDepth s (2 * stA0.epoch) + 2 * s),
              pref2[j.val]'(by omega) = paddedTranscript p x y (epochDepth s (2 * stA0.epoch) + 2 * s) j := hunp.2
          have hDnext : epochDepth s (2 * (stB0.epoch + 1) - 1) = epochDepth s (2 * stA0.epoch) + 2 * s + 1 := by
            unfold epochDepth specAdv
            simp [show 2 * (stB0.epoch + 1) - 1 ≠ 0 by omega, show 2 * stA0.epoch ≠ 0 by omega]
            have : 2 * (stB0.epoch + 1) - 1 = 2 * stA0.epoch + 1 := by omega
            rw [this]; ring
          refine ⟨by omega, by omega, ⟨hlenA, hmA⟩, mk_match
            (show epochDepth s (2 * (stB0.epoch + 1) - 1) =
              (if stB0.epoch + 1 = 0 then 0 else epochDepth s (2 * (stB0.epoch + 1) - 1)) by simp)
            (by simp [hDnext, hlen2]) fun j => ?_⟩
          by_cases hlt : j.val < epochDepth s (2 * stA0.epoch) + 2 * s
          · rw [List.getElem_append_left (by omega)]
            have := hm2 ⟨j.val, hlt⟩
            have hcast := paddedTranscript_castLE p x y
              (show epochDepth s (2 * stA0.epoch) + 2 * s ≤ epochDepth s (2 * (stB0.epoch + 1) - 1) by omega) ⟨j.val, hlt⟩
            exact this.trans hcast.symm
          · have hjeq : j.val = epochDepth s (2 * stA0.epoch) + 2 * s := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hlen2, hjeq, Nat.sub_self, List.getElem_cons_zero]
            have htr : paddedTranscript p x y (epochDepth s (2 * (stB0.epoch + 1) - 1)) j =
                evalPadded p x y true (epochDepth s (2 * stA0.epoch) + 2 * s)
                  (paddedTranscript p x y (epochDepth s (2 * stA0.epoch) + 2 * s)) := by
              have h1 : j = Fin.castLE (show epochDepth s (2 * stA0.epoch) + 2 * s + 1 ≤ epochDepth s (2 * (stB0.epoch + 1) - 1) by omega) (Fin.last _) :=
                Fin.ext (by simp [hjeq])
              rw [h1]
              have h2 := paddedTranscript_castLE p x y (show epochDepth s (2 * stA0.epoch) + 2 * s + 1 ≤ epochDepth s (2 * (stB0.epoch + 1) - 1) by omega) (Fin.last _)
              simpa [paddedTranscript, Fin.snoc_last, hLA_odd] using h2
            rw [htr]
            have harg : ∀ (m : ℕ) (hm : m = epochDepth s (2 * stA0.epoch) + 2 * s) (f : Fin m → Bool),
                (∀ i : Fin m, f i = paddedTranscript p x y (epochDepth s (2 * stA0.epoch) + 2 * s) ⟨i.val, hm ▸ i.isLt⟩) →
                evalPadded p x y true m f =
                  evalPadded p x y true (epochDepth s (2 * stA0.epoch) + 2 * s)
                    (paddedTranscript p x y (epochDepth s (2 * stA0.epoch) + 2 * s)) := by
              intro m hm f hf; subst hm; congr 1; funext i; exact hf i
            exact harg _ hlen2 _ fun i => hm2 ⟨i.val, hlen2 ▸ i.isLt⟩
      · -- No advance in Alice block `r`
        have hacc_eq : epochAcc succ (r + 1) hr = a := by
          conv_lhs => unfold epochAcc; dsimp only
          simp [a, hadv]
        rw [hacc_eq]
        have hB_unch : recvEpochMsg s true (evalPaddedBob p y) stB0
            (if succ ⟨r, hr⟩ = true then some (packEpochMsg s false (evalPaddedAlice p x) stA0) else none) = stB0 := by
          by_cases hsuc : succ ⟨r, hr⟩ = true
          · have ha_ne : a % 2 ≠ 0 := fun h => hadv ⟨by omega, hsuc⟩
            have ha_odd : a % 2 = 1 := by omega
            have hne_ep : stA0.epoch + 1 = stB0.epoch := by omega
            have htag_ne : packEpochMsg s false (evalPaddedAlice p x) stA0
                ⟨specK s - 1, by have := specK_ge_one s; omega⟩ ≠ decide (stB0.epoch % 2 = 1) := by
              simp only [packEpochMsg]
              have : specK s - 1 + 1 = specK s := by have := specK_ge_one s; omega
              simp only [this, ↓reduceIte]
              intro heq
              simp only [decide_eq_decide] at heq
              omega
            simp [hsuc, recvEpochMsg, htag_ne]
          · simp [hsuc, recvEpochMsg]
        rw [hB_unch]
        exact ⟨heA, heB, ⟨hlenA, hmA⟩, ⟨hlenB, hmB⟩⟩
    · -- Bob speaks in block `r` (`r % 2 = 1`); Alice decodes (completely symmetric!)
      have hro : r % 2 = 1 := by omega
      have hdec_r : decide (r % 2 = 1) = true := by simp [hro]
      have hstB1 : specRunBlocks s b G true (evalPaddedBob p y) (r + 1)
          (heard strat.schedule true (Nat.mul_le_mul_left b hr) obsCurr) = stB0 := by
        simp [specRunBlocks, hprevB, hdec_r, stB0]
      have hblkA : (fun j : Fin b =>
          heard strat.schedule false (Nat.mul_le_mul_left b hr) obsCurr ⟨b * r + j.val, by nlinarith [j.isLt]⟩) =
          fun j => if e ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩ then none else
            some (linearEncode G (packEpochMsg s true (evalPaddedBob p y) stB0) j) := by
        funext j
        have hdiv : (b * r + j.val) / b = r := by
          rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]
        have hsch : strat.schedule ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩ = true := by
          simp [strat, specStrategy, blockAltSchedule, hdiv, hro]
        simp only [heard, Fin.castLE_mk, hsch, Bool.true_eq_false, ↓reduceIte, hslot_obs j, hre]
      have hstA1 : specRunBlocks s b G false (evalPaddedAlice p x) (r + 1)
          (heard strat.schedule false (Nat.mul_le_mul_left b hr) obsCurr) =
          recvEpochMsg s false (evalPaddedAlice p x) stA0
            (if succ ⟨r, hr⟩ = true then some (packEpochMsg s true (evalPaddedBob p y) stB0) else none) := by
        simp only [specRunBlocks, hprevA, hdec_r, Bool.true_eq_false, ↓reduceIte, hblkA, stA0]
        rw [linearDecode_spec]
        simp [succ, blockSucc]
      dsimp only
      rw [hstA1, hstB1]
      by_cases hadv : r % 2 = a % 2 ∧ succ ⟨r, hr⟩ = true
      · have ha_odd : a % 2 = 1 := by omega
        have heq_ep : stB0.epoch = stA0.epoch + 1 := by omega
        have hB_ne0 : stB0.epoch ≠ 0 := by omega
        have hacc_eq : epochAcc succ (r + 1) hr = a + 1 := by
          conv_lhs => unfold epochAcc; dsimp only
          simp [a, hadv]
        rw [hacc_eq]
        have htag_eq : packEpochMsg s true (evalPaddedBob p y) stB0
            ⟨specK s - 1, by have := specK_ge_one s; omega⟩ = decide ((stA0.epoch + 1) % 2 = 1) := by
          simp only [packEpochMsg, heq_ep]
          have : specK s - 1 + 1 = specK s := by have := specK_ge_one s; omega
          simp [this]
        set L0 := if stA0.epoch = 0 then 1 else epochDepth s (2 * stA0.epoch)
        have hknown_eq : (List.ofFn fun i : Fin (s + 1) =>
            packEpochMsg s true (evalPaddedBob p y) stB0 ⟨i.val, by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega⟩) =
            extractSpeakerBits stB0.pref L0 (s + 1) := by
          apply List.ext_getElem
          · simp [hextract_len]
          · intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            have hstart : (if stB0.epoch = 1 then 1 else epochDepth s (2 * stB0.epoch - 2)) = L0 := by
              by_cases h0 : stA0.epoch = 0
              · simp [L0, h0, heq_ep]
              · have hne1 : stB0.epoch ≠ 1 := by omega
                simp [L0, h0, hne1, show 2 * stB0.epoch - 2 = 2 * stA0.epoch by omega]
            simp only [List.getElem_ofFn, packEpochMsg, hB_ne0, Bool.true_eq_false, ↓reduceIte, hstart]
            have hne : ¬ (i + 1 = specK s) := by unfold specK; have := Nat.one_le_pow (s + 1) 2 (by norm_num); omega
            simp only [hne, ↓reduceIte]
            rw [list_getD_eq_getElem _ _ _ (by simp [hextract_len]; omega),
              List.getElem_append_left (by simp [hextract_len]; omega)]
        have htree_eq : (List.ofFn fun i : Fin (2 ^ (s + 1) - 2) =>
            packEpochMsg s true (evalPaddedBob p y) stB0 ⟨s + 1 + i.val, by unfold specK; have h2 : 2 ≤ 2 ^ (s + 1) := by { simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le s)) }; omega⟩) =
            packSpecTree (evalPaddedBob p y) stB0.pref s := by
          apply List.ext_getElem
          · simp [hpack_len_treeB]
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, packEpochMsg, hB_ne0, Bool.true_eq_false, ↓reduceIte]
            have hne : ¬ (s + 1 + i + 1 = specK s) := by unfold specK; omega
            simp only [hne, ↓reduceIte]
            rw [list_getD_eq_getElem _ _ _ (by simp [hextract_len, hpack_len_treeB]; omega),
              List.getElem_append_right (by simp [hextract_len])]
            simp [hextract_len]
        have hA_eval : evalPaddedAlice p x = evalPadded p x y false := rfl
        have hB_eval : evalPaddedBob p y = evalPadded p x y true := rfl
        have hL0_odd : decide (L0 % 2 = 1) = true := by
          by_cases h0 : stA0.epoch = 0
          · simp [L0, h0]
          · have h1 : epochDepth s (2 * stA0.epoch) = (2 * stA0.epoch) * (2 * s + 1) + 1 := by
              unfold epochDepth specAdv; simp [show 2 * stA0.epoch ≠ 0 by omega]
            have hmod1 : (2 * stA0.epoch) % 2 = 0 := by omega
            have h2 : epochDepth s (2 * stA0.epoch) % 2 = 1 := by
              rw [h1, Nat.add_mod, Nat.mul_mod, hmod1]; simp
            simp [L0, h0, h2]
        have hLB_eq : epochDepth s (2 * stB0.epoch - 1) = L0 + (2 * (s + 1) - 1) := by
          by_cases h0 : stA0.epoch = 0
          · unfold L0 epochDepth specAdv; simp [h0, heq_ep]; omega
          · unfold L0 epochDepth specAdv
            simp [h0, show 2 * stB0.epoch - 1 ≠ 0 by omega, show 2 * stA0.epoch ≠ 0 by omega]
            have : 2 * stB0.epoch - 1 = 2 * stA0.epoch + 1 := by omega
            rw [this]; ring_nf; omega
        have hlenB' : stB0.pref.length = epochDepth s (2 * stB0.epoch - 1) := by simpa [hB_ne0] using hlenB
        have hmB' := cast_match (show (if stB0.epoch = 0 then 0 else epochDepth s (2 * stB0.epoch - 1)) =
            epochDepth s (2 * stB0.epoch - 1) by simp [hB_ne0]) hlenB hmB
        have hmB'' := cast_match (show (if stB0.epoch = 0 then 0 else epochDepth s (2 * stB0.epoch - 1)) =
            L0 + (2 * (s + 1) - 1) by simp [hB_ne0, hLB_eq]) hlenB hmB
        obtain ⟨hhint_len, hhint_eq⟩ := interleaveKnown_extract p x y true (s + 1) L0 stA0.pref stB0.pref (by omega)
          hlenA (by omega) hmA hmB'' hL0_odd
        have hmid_eq_B : interleaveKnown (evalPadded p x y false) stA0.pref (s + 1)
            (extractSpeakerBits stB0.pref L0 (s + 1)) = stB0.pref := by
          apply List.ext_getElem
          · exact hhint_len.trans (by omega)
          · intro i hi1 hi2
            have h1 := hhint_eq ⟨i, by omega⟩
            have h2 := hmB'' ⟨i, by omega⟩
            exact h1.trans h2.symm
        have hLB_even : decide ((epochDepth s (2 * stB0.epoch - 1)) % 2 = 1) = false := by
          have h1 : epochDepth s (2 * stB0.epoch - 1) = (2 * stB0.epoch - 1) * (2 * s + 1) + 1 := by
            unfold epochDepth specAdv; simp [show 2 * stB0.epoch - 1 ≠ 0 by omega]
          have hmod1 : (2 * stB0.epoch - 1) % 2 = 1 := by omega
          have hmod2 : (2 * s + 1) % 2 = 1 := by omega
          have h2 : epochDepth s (2 * stB0.epoch - 1) % 2 = 0 := by
            rw [h1, Nat.add_mod, Nat.mul_mod, hmod1, hmod2]
          simp [h2]
        have hunp := unpackSpecTree_packSpecTree p x y true s (epochDepth s (2 * stB0.epoch - 1)) stB0.pref
          hlenB' hmB' hLB_even
        set pref2 := unpackSpecTree (evalPadded p x y false) stB0.pref s (packSpecTree (evalPadded p x y true) stB0.pref s)
        have hstA_eq : recvEpochMsg s false (evalPaddedAlice p x) stA0
            (if succ ⟨r, hr⟩ = true then some (packEpochMsg s true (evalPaddedBob p y) stB0) else none) =
            { epoch := stA0.epoch + 1, pref := pref2 ++ [evalPadded p x y false pref2.length (fun j => pref2[j.val]'j.isLt)] } := by
          simp only [hadv.2, ↓reduceIte, recvEpochMsg, Bool.false_eq_true, false_and, htag_eq, ne_eq,
            not_true_eq_false]
          have hmk : ∀ (l1 l2 : List Bool), l1 = l2 →
              ({ epoch := stA0.epoch + 1, pref := l1 ++ [evalPaddedAlice p x l1.length (fun j => l1[j.val]'j.isLt)] } : SpecLocal) =
              { epoch := stA0.epoch + 1, pref := l2 ++ [evalPadded p x y false l2.length (fun j => l2[j.val]'j.isLt)] } := by
            rintro l1 l2 rfl; rfl
          exact hmk _ _ (by rw [hknown_eq, htree_eq, hA_eval, hmid_eq_B]; rfl)
        rw [hstA_eq]
        dsimp only
        have hlen2 : pref2.length = epochDepth s (2 * stB0.epoch - 1) + 2 * s := hunp.1
        have hm2 : ∀ j : Fin (epochDepth s (2 * stB0.epoch - 1) + 2 * s),
            pref2[j.val]'(by omega) = paddedTranscript p x y (epochDepth s (2 * stB0.epoch - 1) + 2 * s) j := hunp.2
        have hDnext : epochDepth s (2 * (stA0.epoch + 1)) = epochDepth s (2 * stB0.epoch - 1) + 2 * s + 1 := by
          unfold epochDepth specAdv
          simp [show 2 * (stA0.epoch + 1) ≠ 0 by omega, show 2 * stB0.epoch - 1 ≠ 0 by omega]
          have : 2 * (stA0.epoch + 1) = (2 * stB0.epoch - 1) + 1 := by omega
          rw [this]; ring
        refine ⟨by omega, by omega, mk_match
          (show epochDepth s (2 * (stA0.epoch + 1)) =
            (if stA0.epoch + 1 = 0 then 1 else epochDepth s (2 * (stA0.epoch + 1))) by simp)
          (by simp [hDnext, hlen2]) fun j => ?_, ⟨hlenB, hmB⟩⟩
        by_cases hlt : j.val < epochDepth s (2 * stB0.epoch - 1) + 2 * s
        · rw [List.getElem_append_left (by omega)]
          have := hm2 ⟨j.val, hlt⟩
          have hcast := paddedTranscript_castLE p x y
            (show epochDepth s (2 * stB0.epoch - 1) + 2 * s ≤ epochDepth s (2 * (stA0.epoch + 1)) by omega) ⟨j.val, hlt⟩
          exact this.trans hcast.symm
        · have hjeq : j.val = epochDepth s (2 * stB0.epoch - 1) + 2 * s := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hlen2, hjeq, Nat.sub_self, List.getElem_cons_zero]
          have htr : paddedTranscript p x y (epochDepth s (2 * (stA0.epoch + 1))) j =
              evalPadded p x y false (epochDepth s (2 * stB0.epoch - 1) + 2 * s)
                (paddedTranscript p x y (epochDepth s (2 * stB0.epoch - 1) + 2 * s)) := by
            have h1 : j = Fin.castLE (show epochDepth s (2 * stB0.epoch - 1) + 2 * s + 1 ≤ epochDepth s (2 * (stA0.epoch + 1)) by omega) (Fin.last _) :=
              Fin.ext (by simp [hjeq])
            rw [h1]
            have h2 := paddedTranscript_castLE p x y (show epochDepth s (2 * stB0.epoch - 1) + 2 * s + 1 ≤ epochDepth s (2 * (stA0.epoch + 1)) by omega) (Fin.last _)
            simpa [paddedTranscript, Fin.snoc_last, hLB_even] using h2
          rw [htr]
          have harg : ∀ (m : ℕ) (hm : m = epochDepth s (2 * stB0.epoch - 1) + 2 * s) (f : Fin m → Bool),
              (∀ i : Fin m, f i = paddedTranscript p x y (epochDepth s (2 * stB0.epoch - 1) + 2 * s) ⟨i.val, hm ▸ i.isLt⟩) →
              evalPadded p x y false m f =
                evalPadded p x y false (epochDepth s (2 * stB0.epoch - 1) + 2 * s)
                  (paddedTranscript p x y (epochDepth s (2 * stB0.epoch - 1) + 2 * s)) := by
            intro m hm f hf; subst hm; congr 1; funext i; exact hf i
          exact harg _ hlen2 _ fun i => hm2 ⟨i.val, hlen2 ▸ i.isLt⟩
      · have hacc_eq : epochAcc succ (r + 1) hr = a := by
          conv_lhs => unfold epochAcc; dsimp only
          simp [a, hadv]
        rw [hacc_eq]
        have hA_unch : recvEpochMsg s false (evalPaddedAlice p x) stA0
            (if succ ⟨r, hr⟩ = true then some (packEpochMsg s true (evalPaddedBob p y) stB0) else none) = stA0 := by
          by_cases hsuc : succ ⟨r, hr⟩ = true
          · have ha_ne : a % 2 ≠ 1 := fun h => hadv ⟨by omega, hsuc⟩
            have ha_even : a % 2 = 0 := by omega
            have hne_ep : stB0.epoch = stA0.epoch := by omega
            have htag_ne : packEpochMsg s true (evalPaddedBob p y) stB0
                ⟨specK s - 1, by have := specK_ge_one s; omega⟩ ≠ decide ((stA0.epoch + 1) % 2 = 1) := by
              simp only [packEpochMsg, hne_ep]
              have : specK s - 1 + 1 = specK s := by have := specK_ge_one s; omega
              simp only [this, ↓reduceIte]
              intro heq
              simp only [decide_eq_decide] at heq
              omega
            simp [hsuc, recvEpochMsg, htag_ne]
          · simp [hsuc, recvEpochMsg]
        rw [hA_unch]
        exact ⟨heA, heB, ⟨hlenA, hmA⟩, ⟨hlenB, hmB⟩⟩

/-- Whenever `epochAcc (blockSucc G e) Nblocks ≥ T / (2*s + 1) + 2`, both parties output the exact
ideal transcript `p.transcript x y`. -/
theorem specStrategy_outputs_of_epochAcc {X Y : Type*} {T s b Nblocks : ℕ}
    (p : AlternatingProtocol X Y T) (hb : 0 < b) (G : Fin b → NonzeroVec (specK s))
    (x : X) (y : Y) (e : Fin (b * Nblocks) → Bool)
    (hdone : T / specAdv s + 2 ≤ epochAcc (blockSucc G e) Nblocks le_rfl) :
    (specStrategy p s b Nblocks hb G).outputs x y e = (p.transcript x y, p.transcript x y) := by
  set stA := specRunBlocks s b G false (evalPaddedAlice p x) Nblocks
      (heard (specStrategy p s b Nblocks hb G).schedule false le_rfl
        ((specStrategy p s b Nblocks hb G).run x y e (b * Nblocks) le_rfl))
  set stB := specRunBlocks s b G true (evalPaddedBob p y) Nblocks
      (heard (specStrategy p s b Nblocks hb G).schedule true le_rfl
        ((specStrategy p s b Nblocks hb G).run x y e (b * Nblocks) le_rfl))
  have hinv := spec_epoch_invariant p hb G x y e Nblocks le_rfl
  obtain ⟨heA, heB, ⟨hlenA, hmA⟩, ⟨hlenB, hmB⟩⟩ := hinv
  change stA.epoch = epochAcc (blockSucc G e) Nblocks le_rfl / 2 at heA
  change stB.epoch = (epochAcc (blockSucc G e) Nblocks le_rfl + 1) / 2 at heB
  change stA.pref.length = (if stA.epoch = 0 then 1 else epochDepth s (2 * stA.epoch)) at hlenA
  change stB.pref.length = (if stB.epoch = 0 then 0 else epochDepth s (2 * stB.epoch - 1)) at hlenB
  have ha_ge : T / specAdv s + 2 ≤ epochAcc (blockSucc G e) Nblocks le_rfl := hdone
  have ha2 : 2 ≤ epochAcc (blockSucc G e) Nblocks le_rfl := le_trans (Nat.le_add_left 2 _) ha_ge
  have hT_le_A : T ≤ (if stA.epoch = 0 then 1 else epochDepth s (2 * stA.epoch)) := by
    have heA_pos : 1 ≤ stA.epoch := by omega
    have hne : stA.epoch ≠ 0 := by omega
    simp only [hne, ↓reduceIte, epochDepth, show 2 * stA.epoch ≠ 0 by omega]
    have hdiv : T < (T / specAdv s + 1) * specAdv s := by
      have hpos : 0 < specAdv s := by unfold specAdv; omega
      have := Nat.div_add_mod T (specAdv s)
      have := Nat.mod_lt T hpos
      nlinarith
    have h2e : T / specAdv s + 1 ≤ 2 * stA.epoch := by omega
    have := Nat.mul_le_mul_right (specAdv s) h2e
    omega
  have hT_le_B : T ≤ (if stB.epoch = 0 then 0 else epochDepth s (2 * stB.epoch - 1)) := by
    have heB_pos : 1 ≤ stB.epoch := by omega
    have hne : stB.epoch ≠ 0 := by omega
    simp only [hne, ↓reduceIte, epochDepth, show 2 * stB.epoch - 1 ≠ 0 by omega]
    have hdiv : T < (T / specAdv s + 1) * specAdv s := by
      have hpos : 0 < specAdv s := by unfold specAdv; omega
      have := Nat.div_add_mod T (specAdv s)
      have := Nat.mod_lt T hpos
      nlinarith
    have h2e : T / specAdv s + 1 ≤ 2 * stB.epoch - 1 := by omega
    have := Nat.mul_le_mul_right (specAdv s) h2e
    omega
  unfold OrderedStrategy.outputs
  ext i
  · change stA.pref.getD i.val false = p.transcript x y i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h1 := hmA ⟨i.val, lt_of_lt_of_le i.isLt hT_le_A⟩
    have h2 := paddedTranscript_castLE p x y hT_le_A i
    exact h1.trans (h2.trans (paddedTranscript_eq_transcript p x y i))
  · change stB.pref.getD i.val false = p.transcript x y i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h1 := hmB ⟨i.val, lt_of_lt_of_le i.isLt hT_le_B⟩
    have h2 := paddedTranscript_castLE p x y hT_le_B i
    exact h1.trans (h2.trans (paddedTranscript_eq_transcript p x y i))

/-! #### 2-state homogeneous MGF contraction for `epochAcc` -/

/-- 2-state weight for `epochAcc`: `1` on active speaker's block, `α` on inactive speaker's block,
`1` once `a ≥ E*`. -/
private def epochWeight (α : ℝ) (Estar r a : ℕ) : ℝ :=
  if a < Estar then (if r % 2 = a % 2 then 1 else α) else 1

/-- Independent block-success expectation: averaging out block `r`'s `b` erasure bits. -/
private theorem maskExpect_block_indep {b Nblocks : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (r : Fin Nblocks) (P_blk : (Fin b → Bool) → Bool)
    (F : (Fin (b * Nblocks) → Bool) → Bool → ℝ)
    (hind : ∀ e e', (∀ t : Fin (b * Nblocks), ¬ (b * r.val ≤ t.val ∧ t.val < b * (r.val + 1)) → e t = e' t) →
      ∀ w, F e w = F e' w) :
    let q : ℝ := maskExpect ε hε hε' (fun eb : Fin b → Bool => if P_blk eb then 0 else 1)
    maskExpect ε hε hε' (fun e : Fin (b * Nblocks) → Bool =>
      F e (P_blk (fun j : Fin b => e ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩))) =
    maskExpect ε hε hε' (fun e : Fin (b * Nblocks) → Bool =>
      (1 - q) * F e true + q * F e false) := by
  intro q
  -- Split `Fin (b * Nblocks)` into block `r` (`Fin b`) and complement `{t // ¬ in block r}`!
  let inBlk (t : Fin (b * Nblocks)) : Prop := b * r.val ≤ t.val ∧ t.val < b * (r.val + 1)
  let eqv : (Fin (b * Nblocks) → Bool) ≃ ((Fin b → Bool) × ({t : Fin (b * Nblocks) // ¬ inBlk t} → Bool)) :=
    { toFun := fun e =>
        (fun j => e ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩,
         fun t => e t.1)
      invFun := fun p t =>
        if h : inBlk t then p.1 ⟨t.val - b * r.val, by
          dsimp [inBlk] at h
          have hbm : b * (r.val + 1) = b * r.val + b := by rw [mul_add, mul_one]
          omega⟩
        else p.2 ⟨t, h⟩
      left_inv := fun e => by
        funext t; dsimp only; split_ifs with h
        · congr 1; apply Fin.ext; dsimp only; dsimp [inBlk] at h; omega
        · rfl
      right_inv := fun ⟨eb, rest⟩ => by
        ext j
        · have hin : inBlk ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩ := by
            dsimp [inBlk]; constructor <;> [omega; nlinarith [j.isLt]]
          simp only [hin, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · simp [j.2] }
  unfold maskExpect
  rw [← eqv.symm.sum_comp, ← eqv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro rest _
  have hF (eb : Fin b → Bool) (w : Bool) : F (eqv.symm (eb, rest)) w = F (eqv.symm (fun _ => false, rest)) w := by
    apply hind; intro t ht; change ¬ inBlk t at ht; simp only [eqv, Equiv.coe_fn_symm_mk, dif_neg ht]
  have hev (eb : Fin b → Bool) :
      (fun j : Fin b => eqv.symm (eb, rest) ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩) = eb := by
    funext j
    have hin : inBlk ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩ := by
      dsimp [inBlk]; constructor <;> [omega; nlinarith [j.isLt]]
    simp only [eqv, Equiv.coe_fn_symm_mk, hin, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hpmf (eb : Fin b → Bool) :
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') (b * Nblocks)).pmf (eqv.symm (eb, rest)) =
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb *
      ∏ t : {t : Fin (b * Nblocks) // ¬ inBlk t}, (ProbDist.bernoulli ε hε hε').pmf (rest t) := by
    unfold Bridge.iidDist; dsimp only
    let eIdx : Fin (b * Nblocks) ≃ (Fin b ⊕ {t : Fin (b * Nblocks) // ¬ inBlk t}) :=
      { toFun := fun t =>
          if h : inBlk t then Sum.inl ⟨t.val - b * r.val, by
            dsimp [inBlk] at h
            have hbm : b * (r.val + 1) = b * r.val + b := by rw [mul_add, mul_one]
            omega⟩
          else Sum.inr ⟨t, h⟩
        invFun := fun s => match s with
          | Sum.inl j => ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩
          | Sum.inr t => t.1
        left_inv := fun t => by
          dsimp only; split_ifs with h
          · apply Fin.ext; dsimp only; dsimp [inBlk] at h; omega
          · rfl
        right_inv := fun s => by
          cases s with
          | inl j =>
            have hin : inBlk ⟨b * r.val + j.val, by nlinarith [r.isLt, j.isLt]⟩ := by
              dsimp [inBlk]; constructor <;> [omega; nlinarith [j.isLt]]
            simp only [hin, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          | inr t => simp [t.2] }
    rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro j _
      have := congrFun (hev eb) j
      simpa [eIdx] using congrArg (ProbDist.bernoulli ε hε hε').pmf this
    · apply Finset.prod_congr rfl; intro t _
      simp [eIdx, eqv, t.2]
  simp_rw [hev, hF, hpmf]
  set P_rest := ∏ t : {t : Fin (b * Nblocks) // ¬ inBlk t}, (ProbDist.bernoulli ε hε hε').pmf (rest t)
  set fT := F (eqv.symm (fun _ => false, rest)) true
  set fF := F (eqv.symm (fun _ => false, rest)) false
  have hsum1 : ∑ eb : Fin b → Bool, (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb = 1 :=
    (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).sum_one
  have hq_def : q = ∑ eb : Fin b → Bool, (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb *
      (if P_blk eb then 0 else 1) := rfl
  have h1q_def : 1 - q = ∑ eb : Fin b → Bool, (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb *
      (if P_blk eb then 1 else 0) := by
    conv_lhs => arg 1; rw [← hsum1]
    rw [hq_def, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro eb _
    cases P_blk eb <;> simp
  have hlhs : ∑ eb : Fin b → Bool,
      ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb * P_rest) * F (eqv.symm (fun _ => false, rest)) (P_blk eb) =
      P_rest * ((1 - q) * fT + q * fF) := by
    rw [h1q_def, hq_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro eb _
    dsimp only [fT, fF]
    cases P_blk eb <;> simp <;> ring
  have hrhs : ∑ eb : Fin b → Bool,
      ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb * P_rest) * ((1 - q) * fT + q * fF) =
      P_rest * ((1 - q) * fT + q * fF) := by
    have : ∀ eb : Fin b → Bool,
        ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb * P_rest) * ((1 - q) * fT + q * fF) =
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf eb * (P_rest * ((1 - q) * fT + q * fF)) :=
      fun _ => by ring
    simp_rw [this, ← Finset.sum_mul, hsum1, one_mul]
  rw [hlhs, hrhs]

/-- One-step homogeneous MGF contraction for `epochAcc`. -/
private theorem epochAcc_mgf_step {s b Nblocks : ℕ} {ε α ρ : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hα : 1 ≤ α) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (G : Fin b → NonzeroVec (specK s)) (Estar : ℕ)
    (hcontr : let q := maskExpect ε hε hε' (fun eb : Fin b → Bool => if spansAfterErasure G eb then 0 else 1)
      α * ((1 - q) * ρ + q * α) ≤ 1)
    (r : ℕ) (hr : r + 1 ≤ Nblocks) :
    maskExpect ε hε hε' (fun e : Fin (b * Nblocks) → Bool =>
      ρ ^ (min (epochAcc (blockSucc G e) (r + 1) hr) Estar) *
        epochWeight α Estar (r + 1) (epochAcc (blockSucc G e) (r + 1) hr) - ρ ^ Estar) ≤
    α⁻¹ * maskExpect ε hε hε' (fun e : Fin (b * Nblocks) → Bool =>
      ρ ^ (min (epochAcc (blockSucc G e) r (Nat.le_of_succ_le hr)) Estar) *
        epochWeight α Estar r (epochAcc (blockSucc G e) r (Nat.le_of_succ_le hr)) - ρ ^ Estar) := by
  have hαpos : 0 < α := by linarith
  have hr' : r ≤ Nblocks := Nat.le_of_succ_le hr
  set q := maskExpect ε hε hε' (fun eb : Fin b → Bool => if spansAfterErasure G eb then 0 else 1)
  let P_blk : (Fin b → Bool) → Bool := fun eb => decide (spansAfterErasure G eb)
  have hq_eq : q = maskExpect ε hε hε' (fun eb : Fin b → Bool => if P_blk eb then 0 else 1) := by
    unfold q; congr 1; funext eb; simp [P_blk]
  let F : (Fin (b * Nblocks) → Bool) → Bool → ℝ := fun e w =>
    let a := epochAcc (blockSucc G e) r hr'
    let a' := if r % 2 = a % 2 ∧ w = true then a + 1 else a
    ρ ^ (min a' Estar) * epochWeight α Estar (r + 1) a' - ρ ^ Estar
  have hind : ∀ e e', (∀ t : Fin (b * Nblocks), ¬ (b * r ≤ t.val ∧ t.val < b * (r + 1)) → e t = e' t) →
      ∀ w, F e w = F e' w := by
    intro e e' heq w
    have hacc : epochAcc (blockSucc G e) r hr' = epochAcc (blockSucc G e') r hr' := by
      have hgen : ∀ (k : ℕ) (hk : k ≤ r),
          epochAcc (blockSucc G e) k (hk.trans hr') = epochAcc (blockSucc G e') k (hk.trans hr') := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk; unfold epochAcc; dsimp only; rw [ihk (Nat.le_of_succ_le hk)]
          have hblk : blockSucc G e ⟨k, lt_of_lt_of_le hk hr'⟩ = blockSucc G e' ⟨k, lt_of_lt_of_le hk hr'⟩ := by
            unfold blockSucc; congr 1
            exact congrArg (spansAfterErasure G) (funext fun j =>
              heq ⟨b * k + j.val, by nlinarith [hk, hr', j.isLt]⟩
                (fun ⟨h1, _⟩ => by dsimp only at h1; nlinarith [j.isLt]))
          rw [hblk]
      exact hgen r le_rfl
    simp only [F, hacc]
  have hstep := maskExpect_block_indep hε hε' ⟨r, hr⟩ P_blk F hind
  rw [← hq_eq] at hstep
  have hlhs : (fun e : Fin (b * Nblocks) → Bool =>
      ρ ^ (min (epochAcc (blockSucc G e) (r + 1) hr) Estar) *
        epochWeight α Estar (r + 1) (epochAcc (blockSucc G e) (r + 1) hr) - ρ ^ Estar) =
      fun e => F e (P_blk (fun j : Fin b => e ⟨b * r + j.val, by nlinarith [hr, j.isLt]⟩)) := by
    funext e; rfl
  rw [hlhs, hstep, ← maskExpect_const_mul]
  apply maskExpect_mono; intro e
  dsimp only [F]
  set a := epochAcc (blockSucc G e) r hr'
  by_cases ha : a < Estar
  · have hmin_a : min a Estar = a := min_eq_left ha.le
    have hmin_a1 : min (a + 1) Estar = a + 1 := min_eq_left ha
    have hρa : 0 ≤ ρ ^ a := pow_nonneg hρ0.le a
    have hinv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
    by_cases hpar : r % 2 = a % 2
    · -- Active speaker's turn: `W(r, a) = 1`; on success `a + 1` has `W(r+1, a+1) = 1`; on fail `W(r+1, a) = α`!
      have hpar1 : ¬ ((r + 1) % 2 = a % 2) := by omega
      have hpar2 : (r + 1) % 2 = (a + 1) % 2 := by omega
      have hw_r : epochWeight α Estar r a = 1 := by simp [epochWeight, ha, hpar]
      have hw_fail : epochWeight α Estar (r + 1) a = α := by simp [epochWeight, ha, hpar1]
      have hw_succ : epochWeight α Estar (r + 1) (a + 1) = 1 := by
        unfold epochWeight; split_ifs <;> simp [hpar2]
      simp only [hpar, and_self, and_false, Bool.false_eq_true, ↓reduceIte, hmin_a, hmin_a1,
        hw_r, hw_fail, hw_succ, mul_one]
      have hcontr' : (1 - q) * ρ + q * α ≤ α⁻¹ := by
        have h1 : α * ((1 - q) * ρ + q * α) ≤ α * α⁻¹ := by rw [mul_inv_cancel₀ hαpos.ne']; exact hcontr
        exact le_of_mul_le_mul_left h1 hαpos
      have hmain : (1 - q) * ρ ^ (a + 1) + q * (ρ ^ a * α) ≤ α⁻¹ * ρ ^ a := by
        rw [pow_succ]
        have : (1 - q) * (ρ ^ a * ρ) + q * (ρ ^ a * α) = ρ ^ a * ((1 - q) * ρ + q * α) := by ring
        rw [this]; nlinarith [hcontr', hρa]
      nlinarith [hmain, pow_nonneg hρ0.le Estar, hinv_le]
    · -- Inactive speaker's turn: `W(r, a) = α`, `W(r+1, a) = 1`!
      have hpar1 : (r + 1) % 2 = a % 2 := by omega
      have hw_r : epochWeight α Estar r a = α := by simp [epochWeight, ha, hpar]
      have hw_r1 : epochWeight α Estar (r + 1) a = 1 := by simp [epochWeight, ha, hpar1]
      simp only [hpar, false_and, ↓reduceIte, hmin_a, hw_r, hw_r1, mul_one]
      have h1 : α⁻¹ * (ρ ^ a * α) = ρ ^ a := by field_simp [hαpos.ne']
      nlinarith [h1, pow_nonneg hρ0.le Estar, hinv_le]
  · -- `a ≥ Estar`: both sides are `0`!
    have ha' : Estar ≤ a := not_lt.mp ha
    have h1 : min a Estar = Estar := min_eq_right ha'
    have h2 : min (a + 1) Estar = Estar := min_eq_right (by omega)
    have hw1 : epochWeight α Estar r a = 1 := by simp [epochWeight, ha]
    have hw2 : epochWeight α Estar (r + 1) a = 1 := by simp [epochWeight, ha]
    have hw3 : epochWeight α Estar (r + 1) (a + 1) = 1 := by
      simp [epochWeight, show ¬ (a + 1 < Estar) by omega]
    by_cases hpar : r % 2 = a % 2 <;> simp [hpar, h1, h2, hw1, hw2, hw3]

/-- Existence of 2-state contraction parameters for any `R_blk < (1 - q) / (1 + q)`. -/
private theorem exists_epoch_contraction {q R_blk : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hR0 : 0 < R_blk) (hRlt : R_blk < (1 - q) / (1 + q)) :
    ∃ t : ℝ, 0 < t ∧
      Real.exp t * ((1 - q) * Real.exp (-t / R_blk) + q * Real.exp t) ≤ 1 := by
  let F : ℝ → ℝ := fun t => Real.exp t * ((1 - q) * Real.exp (-t / R_blk) + q * Real.exp t)
  have hF0 : F 0 = 1 := by simp [F]
  have hderiv : HasDerivAt F ((1 + q) - (1 - q) / R_blk) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - q) * Real.exp ((1 - 1 / R_blk) * t))
        ((1 - q) * (1 - 1 / R_blk)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => (1 - 1 / R_blk) * t) (1 - 1 / R_blk) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (1 - 1 / R_blk)
      have hb := (Real.hasDerivAt_exp ((1 - 1 / R_blk) * 0)).comp 0 ha
      simpa [mul_zero, Real.exp_zero] using hb.const_mul (1 - q)
    have h2 : HasDerivAt (fun t : ℝ => q * Real.exp (2 * t)) (q * 2) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
      have hb := (Real.hasDerivAt_exp (2 * 0)).comp 0 ha
      simpa [mul_zero, Real.exp_zero] using hb.const_mul q
    have hsum := h1.add h2
    have hEq : F = fun t : ℝ => (1 - q) * Real.exp ((1 - 1 / R_blk) * t) + q * Real.exp (2 * t) := by
      funext t; dsimp only [F]
      have he1 : Real.exp t * Real.exp (-t / R_blk) = Real.exp ((1 - 1 / R_blk) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp t * ((1 - q) * Real.exp (-t / R_blk) + q * Real.exp t)
          = (1 - q) * (Real.exp t * Real.exp (-t / R_blk)) + q * (Real.exp t * Real.exp t) := by ring
        _ = _ := by rw [he1, he2]
    rw [hEq]
    exact hsum.congr_deriv (by ring)
  have hneg : (1 + q) - (1 - q) / R_blk < 0 := by
    have hpos : 0 < 1 + q := by linarith
    have hmul : (1 + q) * R_blk < 1 - q := by linarith [(lt_div_iff₀ hpos).mp hRlt]
    have hdiv : 1 + q < (1 - q) / R_blk := (lt_div_iff₀ hR0).mpr hmul
    linarith
  have htend := hderiv.tendsto_slope_zero_right
  have hev := (tendsto_order.mp htend).2 0 hneg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hslope := hδ hmem (show (0 : ℝ) < δ / 2 by linarith)
  simp only [smul_eq_mul, zero_add, hF0] at hslope
  have hneg' : F (δ / 2) - 1 < 0 := by
    have hinv : 0 < (δ / 2)⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  exact le_of_lt (show F (δ / 2) < 1 by linarith)

/-- Formula `R_s(ε, b) = (2s + 1) * (1 - q_{k_s}(b, ε)) / (b * (1 + q_{k_s}(b, ε)))` from Theorem 7. -/
noncomputable def detSpecRate (s b : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) : ℝ :=
  let q := qBlock (specK s) b (specK_ge_one s) ε hε hε'
  ((specAdv s : ℝ) * (1 - q)) / ((b : ℝ) * (1 + q))

/-- **Theorem 7 (Part 1, `thm:deterministic`): Exponential-error deterministic achievability of every
rate `R < R_s(ε, b)`.** -/
theorem det_spec_exp_achievability {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (s b : ℕ) (hb : specK s ≤ b) {R : ℝ} (hR0 : 0 < R)
    (hRlt : R < detSpecRate s b ε hε.le hε'.le) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∃ T0 : ℕ, ∀ T ≥ T0,
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (p : AlternatingProtocol X Y T),
        ∃ N : ℕ, (T : ℝ) ≥ R * (N : ℝ) ∧
          ∃ strat : OrderedStrategy X Y T N,
            ∀ x y, maskExpect ε hε.le hε'.le (fun e =>
              if strat.outputs x y e = (p.transcript x y, p.transcript x y) then 0 else 1) ≤
              C * Real.exp (-c * (T : ℝ)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (specK_ge_one s) hb
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hadv_pos : (0 : ℝ) < (specAdv s : ℝ) := by unfold specAdv; positivity
  obtain ⟨G, hGq⟩ := exists_good_generator (k := specK s) (b := b) (specK_ge_one s) hε.le hε'.le
  set q := maskExpect ε hε.le hε'.le (fun eb : Fin b → Bool => if spansAfterErasure G eb then 0 else 1)
  have hq0 : 0 ≤ q := (maskExpect_const 0).symm.trans_le (maskExpect_mono fun _ => by split_ifs <;> norm_num)
  have hq_le_qBlk : q ≤ qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le := hGq
  have hqBlk_lt1 : qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le < 1 := by
    by_contra hge; push Not at hge
    unfold detSpecRate at hRlt
    have hnum : (specAdv s : ℝ) * (1 - qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le) ≤ 0 := by nlinarith
    have hden : 0 < (b : ℝ) * (1 + qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le) := by nlinarith
    have hle0 : ((specAdv s : ℝ) * (1 - qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le)) /
        ((b : ℝ) * (1 + qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden.le
    dsimp only at hRlt
    linarith
  have hq1 : q < 1 := lt_of_le_of_lt hq_le_qBlk hqBlk_lt1
  have hR_le_q : R < ((specAdv s : ℝ) * (1 - q)) / ((b : ℝ) * (1 + q)) := by
    refine hRlt.trans_le ?_
    unfold detSpecRate; dsimp only
    rw [div_le_div_iff₀ (mul_pos hbR (by linarith)) (mul_pos hbR (by linarith))]
    have hprod : 0 < (specAdv s : ℝ) * (b : ℝ) := mul_pos hadv_pos hbR
    nlinarith
  -- Block-level rate `R_b := R * b / adv_s < (1 - q) / (1 + q)`
  let Rb := R * (b : ℝ) / (specAdv s : ℝ)
  have hRb_pos : 0 < Rb := by positivity
  have hRb_lt : Rb < (1 - q) / (1 + q) := by
    dsimp [Rb]
    rw [div_lt_div_iff₀ hadv_pos (by linarith)]
    have h1 := (lt_div_iff₀ (show 0 < (b : ℝ) * (1 + q) by nlinarith)).mp hR_le_q
    nlinarith
  let Rb0 := (Rb + (1 - q) / (1 + q)) / 2
  have hRb_lt_Rb0 : Rb < Rb0 := by dsimp [Rb0]; linarith
  have hRb0_lt : Rb0 < (1 - q) / (1 + q) := by dsimp [Rb0]; linarith
  obtain ⟨t, htpos, hcontr⟩ := exists_epoch_contraction hq0 hq1 (by linarith) hRb0_lt
  let α := Real.exp t
  let ρ := Real.exp (-t / Rb0)
  have hα : 1 ≤ α := Real.one_le_exp htpos.le
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by linarith))
  have hρ_inv : 0 < ρ⁻¹ - 1 := by rw [sub_pos, one_lt_inv₀ hρ0]; exact hρ1
  -- Exponential decay rate `c := t * (1 / Rb - 1 / Rb0) / (2 * adv_s) > 0`
  let gap := t * (1 / Rb - 1 / Rb0)
  have hgap_pos : 0 < gap := by
    dsimp [gap]; apply mul_pos htpos
    rw [sub_pos, one_div_lt_one_div (by linarith) hRb_pos]; exact hRb_lt_Rb0
  let c := gap / (2 * (specAdv s : ℝ))
  have hc_pos : 0 < c := by positivity
  let C := (α / (ρ⁻¹ - 1)) * Real.exp (t * (1 + 3 / Rb0))
  have hC_pos : 0 < C := by positivity
  -- Choose `T0` large enough that `Nblocks = ⌊T / (R * b)⌋` gives `t * (Nblocks - Estar / Rb0) ≥ c * T - t*(1 + 3/Rb0)`
  refine ⟨C, c, hC_pos, hc_pos, Nat.ceil (6 * (specAdv s : ℝ) / (Rb0 * (1 / Rb - 1 / Rb0))) + 1, ?_⟩
  intro T hT X Y _ _ p
  let Nblocks := Nat.floor ((T : ℝ) / (R * (b : ℝ)))
  refine ⟨b * Nblocks, ?_, specStrategy p s b Nblocks hb_pos G, fun x y => ?_⟩
  · -- `T ≥ R * (b * Nblocks)`
    have hfl : (Nblocks : ℝ) ≤ (T : ℝ) / (R * (b : ℝ)) := Nat.floor_le (by positivity)
    have hmul := (le_div_iff₀ (show 0 < R * (b : ℝ) by positivity)).mp hfl
    push_cast; nlinarith
  · -- Bound worst-case error via `epochAcc_mgf_step` + Markov!
    let Estar := T / specAdv s + 2
    have hmgf : maskExpect ε hε.le hε'.le (fun e : Fin (b * Nblocks) → Bool =>
        ρ ^ (min (epochAcc (blockSucc G e) Nblocks le_rfl) Estar) *
          epochWeight α Estar Nblocks (epochAcc (blockSucc G e) Nblocks le_rfl) - ρ ^ Estar) ≤
        α⁻¹ ^ Nblocks * α := by
      have hrec : ∀ (r : ℕ) (hr : r ≤ Nblocks),
          maskExpect ε hε.le hε'.le (fun e : Fin (b * Nblocks) → Bool =>
            ρ ^ (min (epochAcc (blockSucc G e) r hr) Estar) *
              epochWeight α Estar r (epochAcc (blockSucc G e) r hr) - ρ ^ Estar) ≤
          α⁻¹ ^ r * α := by
        intro r; induction r with
        | zero =>
          intro _
          simp only [pow_zero, one_mul, epochAcc, Nat.zero_min]
          have hle : ∀ e : Fin (b * Nblocks) → Bool,
              epochWeight α Estar 0 0 - ρ ^ Estar ≤ α := by
            intro e; unfold epochWeight
            split_ifs <;> linarith [hα, pow_nonneg hρ0.le Estar]
          exact (maskExpect_mono (ε := ε) (hε := hε.le) (hε' := hε'.le) hle).trans_eq (maskExpect_const α)
        | succ r ihr =>
          intro hr
          have h1 := epochAcc_mgf_step hε.le hε'.le hα hρ0 hρ1.le G Estar hcontr r hr
          have h2 := ihr (Nat.le_of_succ_le hr)
          rw [show α⁻¹ ^ (r + 1) * α = α⁻¹ * (α⁻¹ ^ r * α) by rw [pow_succ']; ring]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith)))
      exact hrec Nblocks le_rfl
    have hpw : ∀ e : Fin (b * Nblocks) → Bool,
        (ρ ^ Estar * (ρ⁻¹ - 1)) *
          (if (specStrategy p s b Nblocks hb_pos G).outputs x y e = (p.transcript x y, p.transcript x y) then 0 else 1) ≤
        ρ ^ (min (epochAcc (blockSucc G e) Nblocks le_rfl) Estar) *
          epochWeight α Estar Nblocks (epochAcc (blockSucc G e) Nblocks le_rfl) - ρ ^ Estar := by
      intro e
      by_cases hdone : Estar ≤ epochAcc (blockSucc G e) Nblocks le_rfl
      · rw [specStrategy_outputs_of_epochAcc p hb_pos G x y e hdone]
        simp only [↓reduceIte, mul_zero, min_eq_right hdone, epochWeight, not_lt.mpr hdone, mul_one, sub_self, le_rfl]
      · have hlt : epochAcc (blockSucc G e) Nblocks le_rfl < Estar := not_le.mp hdone
        have hW : 1 ≤ epochWeight α Estar Nblocks (epochAcc (blockSucc G e) Nblocks le_rfl) := by
          unfold epochWeight; split_ifs <;> linarith
        have hpow : ρ ^ Estar ≤ ρ ^ (epochAcc (blockSucc G e) Nblocks le_rfl + 1) :=
          pow_le_pow_of_le_one hρ0.le hρ1.le hlt
        have hpow' : ρ ^ Estar * ρ⁻¹ ≤ ρ ^ (epochAcc (blockSucc G e) Nblocks le_rfl) := by
          rw [pow_succ] at hpow; exact (mul_inv_le_iff₀ hρ0).mpr hpow
        have hρa : 0 ≤ ρ ^ (epochAcc (blockSucc G e) Nblocks le_rfl) := pow_nonneg hρ0.le _
        have hind_le : (if (specStrategy p s b Nblocks hb_pos G).outputs x y e = (p.transcript x y, p.transcript x y) then (0 : ℝ) else 1) ≤ 1 := by
          split_ifs <;> norm_num
        rw [min_eq_left hlt.le]
        have hgap_nn : 0 ≤ ρ ^ Estar * (ρ⁻¹ - 1) := by positivity
        nlinarith
    have hmarkov : (ρ ^ Estar * (ρ⁻¹ - 1)) * maskExpect ε hε.le hε'.le (fun e =>
        if (specStrategy p s b Nblocks hb_pos G).outputs x y e = (p.transcript x y, p.transcript x y) then 0 else 1) ≤
        α⁻¹ ^ Nblocks * α := by
      rw [← maskExpect_const_mul]
      exact (maskExpect_mono hpw).trans hmgf
    have hdiv := (le_div_iff₀' (show 0 < ρ ^ Estar * (ρ⁻¹ - 1) by positivity)).mpr hmarkov
    refine hdiv.trans ?_
    have hα_pow : α⁻¹ ^ Nblocks = Real.exp (-t * (Nblocks : ℝ)) := by
      dsimp [α]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    have hρ_pow : ρ ^ Estar = Real.exp (-t * ((Estar : ℝ) / Rb0)) := by
      dsimp [ρ]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hα_pow, hρ_pow]
    have hrew : Real.exp (-t * (Nblocks : ℝ)) * α / (Real.exp (-t * ((Estar : ℝ) / Rb0)) * (ρ⁻¹ - 1)) =
        (α / (ρ⁻¹ - 1)) * Real.exp (-t * ((Nblocks : ℝ) - (Estar : ℝ) / Rb0)) := by
      have hexp_eq : Real.exp (-t * ((Nblocks : ℝ) - (Estar : ℝ) / Rb0)) =
          Real.exp (-t * (Nblocks : ℝ)) / Real.exp (-t * ((Estar : ℝ) / Rb0)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hexp_eq]
      field_simp [(Real.exp_pos _).ne', hρ_inv.ne']
    rw [hrew]
    dsimp only [C]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    -- Bound `(Nblocks : ℝ) - (Estar : ℝ) / Rb0` from below!
    have hfl : (T : ℝ) / (R * (b : ℝ)) - 1 < (Nblocks : ℝ) := Nat.sub_one_lt_floor _
    have hT_div : (T : ℝ) / (R * (b : ℝ)) = ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb) := by
      dsimp [Rb]; field_simp [hR0.ne', hbR.ne', hadv_pos.ne']
    have hE_le : (Estar : ℝ) ≤ (T : ℝ) / (specAdv s : ℝ) + 2 := by
      dsimp [Estar]; push_cast
      have : ((T / specAdv s : ℕ) : ℝ) ≤ (T : ℝ) / (specAdv s : ℝ) := Nat.cast_div_le
      linarith
    have hdiff : ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb - 1 / Rb0) - (1 + 2 / Rb0) ≤
        (Nblocks : ℝ) - (Estar : ℝ) / Rb0 := by
      have h1 : (Estar : ℝ) / Rb0 ≤ ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb0) + 2 / Rb0 := by
        have := div_le_div_of_nonneg_right hE_le (show (0 : ℝ) ≤ Rb0 by linarith)
        linarith [show ((T : ℝ) / (specAdv s : ℝ) + 2) / Rb0 = ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb0) + 2 / Rb0 by ring]
      linarith
    have hT_big : 2 / Rb0 ≤ ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb - 1 / Rb0) / 2 := by
      have hceil : 6 * (specAdv s : ℝ) / (Rb0 * (1 / Rb - 1 / Rb0)) ≤ (T : ℝ) := by
        have h1 : (Nat.ceil (6 * (specAdv s : ℝ) / (Rb0 * (1 / Rb - 1 / Rb0))) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast Nat.le_of_succ_le hT
        exact (Nat.le_ceil _).trans h1
      have hpos1 : 0 < 1 / Rb - 1 / Rb0 := by
        rw [sub_pos, one_div_lt_one_div (by linarith) hRb_pos]; exact hRb_lt_Rb0
      have hmul := (div_le_iff₀ (show 0 < Rb0 * (1 / Rb - 1 / Rb0) by positivity)).mp hceil
      have hdiv : 6 ≤ (T : ℝ) * (Rb0 * (1 / Rb - 1 / Rb0)) / (specAdv s : ℝ) :=
        (le_div_iff₀ hadv_pos).mpr hmul
      have hdiv2 := (div_le_iff₀ (show 0 < Rb0 by linarith)).mpr (by
        calc 4 ≤ 6 := by norm_num
          _ ≤ (T : ℝ) * (Rb0 * (1 / Rb - 1 / Rb0)) / (specAdv s : ℝ) := hdiv
          _ = ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb - 1 / Rb0) * Rb0 := by ring)
      linarith [show (4 : ℝ) / Rb0 = 2 * (2 / Rb0) by ring]
    -- Combine: `-t * (Nblocks - Estar / Rb0) ≤ t * (1 + 3/Rb0) - c * T`
    have h_cT : c * (T : ℝ) = t * (((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb - 1 / Rb0) / 2) := by
      dsimp [c, gap]; ring
    have hmul_t := mul_le_mul_of_nonneg_left (show ((T : ℝ) / (specAdv s : ℝ)) * (1 / Rb - 1 / Rb0) / 2 - 1 ≤
      (Nblocks : ℝ) - (Estar : ℝ) / Rb0 by linarith) htpos.le
    have h3 : 0 ≤ t * (3 / Rb0) := by positivity
    linarith

/-- Corollary: `detSpecRate s b ε ≤ detCapacity ε` for every `s ≥ 0` and `b ≥ k_s`. -/
theorem detSpecRate_le_detCapacity {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (s b : ℕ) (hb : specK s ≤ b) :
    detSpecRate s b ε hε.le hε'.le ≤ detCapacity ε hε.le hε'.le := by
  have hbdd : BddAbove (insert 0 {R | DetAchievable ε hε.le hε'.le R}) :=
    ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.2.1⟩
  by_cases hpos : 0 < detSpecRate s b ε hε.le hε'.le
  · have hle1 : detSpecRate s b ε hε.le hε'.le ≤ 1 := by
      -- Since `2s + 1 ≤ s + 2^(s+1) = k_s ≤ b` and `(1-q)/(1+q) ≤ 1`!
      unfold detSpecRate
      have hq0 : 0 ≤ qBlock (specK s) b (specK_ge_one s) ε hε.le hε'.le := by
        unfold qBlock
        haveI := nonempty_nonzeroVec (specK_ge_one s)
        exact (distExpect_const (ProbDist.uniform : ProbDist (Fin b → NonzeroVec (specK s))) 0).symm.le.trans <|
          distExpect_mono _ fun G =>
            (maskExpect_const (ε := ε) (hε := hε.le) (hε' := hε'.le) (0 : ℝ)).symm.le.trans <|
              maskExpect_mono fun _ => by split_ifs <;> norm_num
      have hadv_le_k : specAdv s ≤ specK s := by
        unfold specAdv specK
        have : s + 1 ≤ 2 ^ (s + 1) := le_of_lt (Nat.lt_two_pow_self)
        omega
      have hadv_le_b : (specAdv s : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hadv_le_k.trans hb)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (specK_ge_one s) hb)
      rw [div_le_one (by nlinarith)]
      nlinarith
    apply le_of_forall_pos_lt_add
    intro η hη
    let R := max (detSpecRate s b ε hε.le hε'.le - η / 2) (detSpecRate s b ε hε.le hε'.le / 2)
    have hR0 : 0 < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hRlt : R < detSpecRate s b ε hε.le hε'.le := max_lt (by linarith) (by linarith)
    have hach : DetAchievable ε hε.le hε'.le R := by
      refine ⟨hR0, by linarith, fun δ hδ => ?_⟩
      obtain ⟨C, c, hC, hc, T0, hT0⟩ := det_spec_exp_achievability hε hε' s b hb hR0 hRlt
      have htend : Tendsto (fun T : ℕ => C * Real.exp (-c * (T : ℝ))) atTop (𝓝 0) := by
        have h := (Real.tendsto_exp_neg_atTop_nhds_zero).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
        simpa [Function.comp_apply, mul_zero] using h.const_mul C
      obtain ⟨T1, hT1⟩ := (tendsto_order.mp htend).2 δ hδ |> Filter.eventually_atTop.mp
      refine ⟨max T0 T1, fun T hT X Y _ _ p => ?_⟩
      obtain ⟨N, hNR, strat, hstrat⟩ := hT0 T (le_trans (le_max_left _ _) hT) X Y p
      exact ⟨N, hNR, strat, fun x y => (hstrat x y).trans (hT1 T (le_trans (le_max_right _ _) hT)).le⟩
    have hle : R ≤ detCapacity ε hε.le hε'.le := le_csSup hbdd (Set.mem_insert_of_mem _ hach)
    have hmax : detSpecRate s b ε hε.le hε'.le - η / 2 ≤ R := le_max_left _ _
    linarith [hle, hmax, hη]
  · exact (not_lt.mp hpos).trans (le_csSup hbdd (Set.mem_insert 0 _))

/-! #### Poisson limit as `ε → 1⁻` (Part 2 of Theorem 7) -/

/-- Exact probability `p_span(k, m)` that `m` i.i.d. uniform vectors in `F_2^k \ {0}` span `F_2^k`. -/
noncomputable def pSpan (k m : ℕ) (hk : 1 ≤ k) : ℝ :=
  haveI : Nonempty (NonzeroVec k) := nonempty_nonzeroVec hk
  distExpect (ProbDist.uniform : ProbDist (Fin m → NonzeroVec k)) (fun M =>
    if Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | ∃ j : Fin m, (M j).1 = v} = ⊤ then 1 else 0)

theorem pSpan_nonneg (k m : ℕ) (hk : 1 ≤ k) : 0 ≤ pSpan k m hk := by
  unfold pSpan
  haveI := nonempty_nonzeroVec hk
  exact (distExpect_const (ProbDist.uniform : ProbDist (Fin m → NonzeroVec k)) 0).symm.le.trans <|
    distExpect_mono _ fun _ => by split_ifs <;> norm_num

theorem pSpan_le_one (k m : ℕ) (hk : 1 ≤ k) : pSpan k m hk ≤ 1 := by
  unfold pSpan
  haveI := nonempty_nonzeroVec hk
  exact (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans
    (distExpect_const (ProbDist.uniform : ProbDist (Fin m → NonzeroVec k)) 1).le

/-- Poisson limit block-erasure probability `q_k^Pois(λ) = 1 - ∑_{m=0}^∞ e^{-λ} (λ^m / m!) p_span(k, m)`. -/
noncomputable def qPois (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) : ℝ :=
  1 - ∑' m : ℕ, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk

/-- Binomial decomposition of `1 - qBlock k b ε`. -/
theorem one_sub_qBlock_eq_binom {k b : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    1 - qBlock k b hk ε hε hε' =
      ∑ m ∈ Finset.range (b + 1),
        ((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) * pSpan k m hk := by
  haveI : Nonempty (NonzeroVec k) := nonempty_nonzeroVec hk
  -- Swap expectations over `G` and `e`, then group `e` by `m = |{j | e j = false}|`!
  have h1 : 1 - qBlock k b hk ε hε hε' =
      maskExpect ε hε hε' (fun e : Fin b → Bool =>
        distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
          if spansAfterErasure G e then (1 : ℝ) else 0)) := by
    unfold qBlock
    have hswap : distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
        maskExpect ε hε hε' (fun e : Fin b → Bool => if spansAfterErasure G e then (0 : ℝ) else 1)) =
      maskExpect ε hε hε' (fun e : Fin b → Bool =>
        distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
          if spansAfterErasure G e then (0 : ℝ) else 1)) := by
      unfold distExpect maskExpect
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    conv_lhs => arg 1; rw [← maskExpect_const (n := b) (ε := ε) (hε := hε) (hε' := hε') (1 : ℝ)]
    unfold maskExpect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_sub]; congr 1
    conv_lhs => arg 1; rw [← distExpect_const (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) 1]
    unfold distExpect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro G _
    rw [← mul_sub]; congr 1; by_cases hsp : spansAfterErasure G e <;> simp [hsp]
  rw [h1]
  -- For any fixed `e` with `m` unerased positions, the uniform expectation over `G` equals `pSpan k m hk`!
  have hfixed (e : Fin b → Bool) :
      distExpect (ProbDist.uniform : ProbDist (Fin b → NonzeroVec k)) (fun G =>
        if spansAfterErasure G e then 1 else 0) =
      pSpan k (Finset.univ.filter fun j : Fin b => e j = false).card hk := by
    set S := Finset.univ.filter fun j : Fin b => e j = false
    set m := S.card
    let eS : {j : Fin b // e j = false} ≃ Fin m :=
      (Equiv.subtypeEquivRight (fun j => by change e j = false ↔ j ∈ S; simp [S])).trans (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe]))
    let eqv : (Fin b → NonzeroVec k) ≃ ((Fin m → NonzeroVec k) × ({j : Fin b // e j = true} → NonzeroVec k)) :=
      { toFun := fun G => (fun i => G (eS.symm i).1, fun j => G j.1)
        invFun := fun p j =>
          if h : e j = false then p.1 (eS ⟨j, h⟩)
          else p.2 ⟨j, by cases he : e j <;> simp_all⟩
        left_inv := fun G => by
          funext j; dsimp only; split_ifs with h
          · simp [eS.symm_apply_apply]
          · rfl
        right_inv := fun ⟨M, R⟩ => by
          ext i
          · dsimp only; simp [(eS.symm i).2, eS.apply_symm_apply]
          · dsimp only; simp [i.2] }
    unfold distExpect pSpan
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    have hsp (M : Fin m → NonzeroVec k) (R : {j : Fin b // e j = true} → NonzeroVec k) :
        spansAfterErasure (eqv.symm (M, R)) e ↔
        Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | ∃ i : Fin m, (M i).1 = v} = ⊤ := by
      unfold spansAfterErasure; apply Eq.congr_left; apply congrArg (Submodule.span (ZMod 2)); ext v; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨eS ⟨j, hj⟩, by simp [eqv, hj]⟩
      · rintro ⟨i, rfl⟩; exact ⟨(eS.symm i).1, (eS.symm i).2, by simp [eqv, (eS.symm i).2, eS.apply_symm_apply]⟩
    have hcard : (Fintype.card (Fin b → NonzeroVec k) : ℝ) =
        (Fintype.card (Fin m → NonzeroVec k) : ℝ) *
        (Fintype.card ({j : Fin b // e j = true} → NonzeroVec k) : ℝ) := by
      exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
    have hcardR : (Fintype.card ({j : Fin b // e j = true} → NonzeroVec k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    apply Finset.sum_congr rfl; intro M _
    simp only [ProbDist.uniform, hsp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hcardR]
  simp_rw [hfixed]
  -- Group `e : Fin b → Bool` by `m = |{j | e j = false}|`!
  unfold maskExpect
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin b → Bool => (Finset.univ.filter fun j : Fin b => e j = false).card)
    (t := Finset.range (b + 1)) (fun e _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin b => e j = false))))]
  apply Finset.sum_congr rfl; intro m hm
  have hmul_sum : ∑ x ∈ Finset.univ.filter (fun e : Fin b → Bool => (Finset.univ.filter fun j : Fin b => e j = false).card = m),
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf x *
        pSpan k (Finset.univ.filter fun j : Fin b => x j = false).card hk =
      (∑ x ∈ Finset.univ.filter (fun e : Fin b → Bool => (Finset.univ.filter fun j : Fin b => e j = false).card = m),
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf x) * pSpan k m hk := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [hmul_sum]
  congr 1
  -- Every `e` with `m` falses has pmf `(1 - ε)^m * ε^(b - m)`, and there are `b.choose m` such `e`!
  have hpmf_eq : ∀ e ∈ Finset.univ.filter (fun e : Fin b → Bool => (Finset.univ.filter fun j : Fin b => e j = false).card = m),
      (Bridge.iidDist (ProbDist.bernoulli ε hε hε') b).pmf e = (1 - ε) ^ m * ε ^ (b - m) := by
    intro e he
    have hcard_f : (Finset.univ.filter fun j : Fin b => e j = false).card = m := (Finset.mem_filter.mp he).2
    have hcard_t : (Finset.univ.filter fun j : Fin b => e j = true).card = b - m := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b))) (fun j => e j = false)
      have hconv : (Finset.univ.filter fun j : Fin b => ¬ e j = false) = Finset.univ.filter fun j : Fin b => e j = true := by
        ext j; cases e j <;> simp
      rw [hconv, hcard_f, Finset.card_univ, Fintype.card_fin] at htot
      omega
    unfold Bridge.iidDist; dsimp only
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j : Fin b => e j = false)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin b => e j = false), (ProbDist.bernoulli ε hε hε').pmf (e j) =
        (1 - ε) ^ m := by
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.prod_const, hcard_f]
      simp [ProbDist.bernoulli]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin b => ¬ e j = false), (ProbDist.bernoulli ε hε hε').pmf (e j) =
        ε ^ (b - m) := by
      have hconv : (Finset.univ.filter fun j : Fin b => ¬ e j = false) = Finset.univ.filter fun j : Fin b => e j = true := by
        ext j; cases e j <;> simp
      rw [hconv, Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.prod_const, hcard_t]
      simp [ProbDist.bernoulli]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hpmf_eq, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  -- Cardinality of `{e : Fin b → Bool | |{j | e j = false}| = m}` is `b.choose m`!
  have hbij : (Finset.univ.filter (fun e : Fin b → Bool => (Finset.univ.filter fun j : Fin b => e j = false).card = m)).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin b))).card := by
    apply Finset.card_bij (fun e _ => Finset.univ.filter fun j : Fin b => e j = false)
    · intro e he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩
    · intro e₁ _ e₂ _ heq
      funext j
      have hiff : e₁ j = false ↔ e₂ j = false := by
        have := Finset.ext_iff.mp heq j; simpa using this
      cases h1 : e₁ j <;> cases h2 : e₂ j <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun j => decide (j ∉ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (Finset.univ.filter fun j : Fin b => decide (j ∉ S) = false) = S := by
          ext j; simp
        rw [this, hS.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Finite product of convergent real functions converges to the product of limits. -/
private theorem tendsto_finset_prod' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite sum of convergent real functions converges to the sum of limits. -/
private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Poisson PMFs sum to `1`. -/
private theorem hasSum_poisson_one (lam : ℝ) :
    HasSum (fun m : ℕ => Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ))) 1 := by
  have hexp : HasSum (fun m : ℕ => lam ^ m / (m.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp lam
  have h := hexp.mul_left (Real.exp (-lam))
  simpa [← Real.exp_add] using h

/-- Binomial PMF converges to Poisson PMF as `ε → 1⁻` with `b(ε) = ⌊λ / (1 - ε)⌋₊`. -/
private theorem binom_pmf_tendsto_poisson {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    Tendsto (fun ε : ℝ =>
      (((Nat.floor (lam / (1 - ε))).choose m : ℝ) * (1 - ε) ^ m * ε ^ (Nat.floor (lam / (1 - ε)) - m)))
      (𝓝[<] 1) (𝓝 (Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)))) := by
  -- Write `(b.choose m) * (1 - ε)^m = (∏_{j=0}^{m-1} ((b - j) * (1 - ε))) / m!` and `ε^(b - m) → exp(-lam)`!
  have hp_tend : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 1 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hb_mul : Tendsto (fun ε : ℝ => (Nat.floor (lam / (1 - ε)) : ℝ) * (1 - ε)) (𝓝[<] 1) (𝓝 lam) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hp_tend) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < 1 - ε := sub_pos.mpr hε
      have hfl : lam / (1 - ε) - 1 < (Nat.floor (lam / (1 - ε)) : ℝ) := Nat.sub_one_lt_floor _
      have := mul_le_mul_of_nonneg_right hfl.le hpos.le
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < 1 - ε := sub_pos.mpr hε
      have hfl : (Nat.floor (lam / (1 - ε)) : ℝ) ≤ lam / (1 - ε) := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hpos).mp hfl
  have hlog_ratio : Tendsto (fun ε : ℝ => Real.log ε / (1 - ε)) (𝓝[<] 1) (𝓝 (-1)) := by
    have h := (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
    simp only [inv_one, slope_fun_def_field, Real.log_one, sub_zero] at h
    have hneg := h.neg
    convert hneg using 1
    ext ε; rw [← neg_sub, div_neg]
  have hpow_tend : Tendsto (fun ε : ℝ => ε ^ (Nat.floor (lam / (1 - ε)) - m)) (𝓝[<] 1) (𝓝 (Real.exp (-lam))) := by
    have hbm : Tendsto (fun ε : ℝ => ((Nat.floor (lam / (1 - ε)) : ℝ) - (m : ℝ)) * (1 - ε)) (𝓝[<] 1) (𝓝 lam) := by
      have h2 := hb_mul.sub (hp_tend.const_mul (m : ℝ))
      simpa [sub_mul, mul_zero] using h2
    have hexp_arg : Tendsto (fun ε : ℝ => (((Nat.floor (lam / (1 - ε)) : ℝ) - (m : ℝ)) * (1 - ε)) * (Real.log ε / (1 - ε)))
        (𝓝[<] 1) (𝓝 (-lam)) := by
      simpa using hbm.mul hlog_ratio
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    have hev : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε ∧ m ≤ Nat.floor (lam / (1 - ε)) := by
      have h1 : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε :=
        (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ ε : ℝ in 𝓝[<] 1, lam / (m + 1 : ℝ) > 1 - ε :=
        (tendsto_order.mp hp_tend).2 (lam / (m + 1 : ℝ)) (by positivity)
      filter_upwards [h1, h2, self_mem_nhdsWithin] with ε hε0 hεm hε1
      refine ⟨hε0, Nat.le_floor ?_⟩
      have hpos : 0 < 1 - ε := sub_pos.mpr hε1
      rw [le_div_iff₀ hpos]
      have hlt := (lt_div_iff₀ (show (0 : ℝ) < (m + 1 : ℝ) by positivity)).mp hεm
      nlinarith
    apply hexp.congr'
    filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨hε0, hmle⟩ hε1
    dsimp only [Function.comp_apply]
    have hpos : (1 : ℝ) - ε ≠ 0 := (sub_pos.mpr hε1).ne'
    have hcast : ((Nat.floor (lam / (1 - ε)) - m : ℕ) : ℝ) = (Nat.floor (lam / (1 - ε)) : ℝ) - (m : ℝ) :=
      Nat.cast_sub hmle
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hε0, hcast]
    congr 1; field_simp [hpos]
  have hfall_tend : Tendsto (fun ε : ℝ =>
      (((Nat.floor (lam / (1 - ε))).choose m : ℝ) * (1 - ε) ^ m))
      (𝓝[<] 1) (𝓝 (lam ^ m / (m.factorial : ℝ))) := by
    have hprod : Tendsto (fun ε : ℝ => ∏ j ∈ Finset.range m, ((Nat.floor (lam / (1 - ε)) : ℝ) - (j : ℝ)) * (1 - ε))
        (𝓝[<] 1) (𝓝 (∏ _j ∈ Finset.range m, lam)) := by
      apply tendsto_finset_prod'; intro j _
      have h := hb_mul.sub (hp_tend.const_mul (j : ℝ))
      simpa [sub_mul, mul_zero] using h
    rw [Finset.prod_const, Finset.card_range] at hprod
    have hdiv := hprod.div_const (m.factorial : ℝ)
    have hev : ∀ᶠ ε : ℝ in 𝓝[<] 1, m ≤ Nat.floor (lam / (1 - ε)) := by
      have h2 : ∀ᶠ ε : ℝ in 𝓝[<] 1, lam / (m + 1 : ℝ) > 1 - ε :=
        (tendsto_order.mp hp_tend).2 (lam / (m + 1 : ℝ)) (by positivity)
      filter_upwards [h2, self_mem_nhdsWithin] with ε hεm hε1
      apply Nat.le_floor
      have hpos : 0 < 1 - ε := sub_pos.mpr hε1
      rw [le_div_iff₀ hpos]
      have hlt := (lt_div_iff₀ (show (0 : ℝ) < (m + 1 : ℝ) by positivity)).mp hεm
      nlinarith
    apply hdiv.congr'
    filter_upwards [hev] with ε hmle
    set b := Nat.floor (lam / (1 - ε))
    have hdesc : ((b.choose m : ℝ) * (m.factorial : ℝ)) = ∏ j ∈ Finset.range m, ((b : ℝ) - (j : ℝ)) := by
      have hnat : b.choose m * m.factorial = b.descFactorial m := by
        rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have hcast : ((b.choose m : ℝ) * (m.factorial : ℝ)) = (b.descFactorial m : ℝ) := by exact_mod_cast hnat
      rw [hcast, Nat.descFactorial_eq_prod_range]
      push_cast
      apply Finset.prod_congr rfl; intro j hj
      exact Nat.cast_sub (le_trans (Finset.mem_range.mp hj).le hmle)
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hdesc]
    field_simp [hfac]
  simpa [mul_comm] using hfall_tend.mul hpow_tend

/-- `qBlock k ⌊λ/(1-ε)⌋ ε → qPois k λ` as `ε → 1⁻`. -/
theorem qBlock_tendsto_qPois {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ =>
      if h : 0 ≤ ε ∧ ε ≤ 1 then qBlock k (Nat.floor (lam / (1 - ε))) hk ε h.1 h.2 else 0)
      (𝓝[<] 1) (𝓝 (qPois k hk lam)) := by
  -- Show `1 - qBlock → ∑' m, exp(-lam) * (lam^m / m!) * pSpan k m` via finite truncation at `M`!
  have hpois_sum : HasSum (fun m : ℕ => Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ))) 1 :=
    hasSum_poisson_one lam
  have hterm_summable : Summable (fun m : ℕ => Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk) := by
    apply Summable.of_nonneg_of_le (fun m => by have := pSpan_nonneg k m hk; positivity)
      (fun m => by
        have := pSpan_le_one k m hk
        have hnn : 0 ≤ Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) := by positivity
        nlinarith)
      hpois_sum.summable
  -- Prove convergence of `1 - qBlock` to `tsum`, then take `1 - ·`!
  have hmain : Tendsto (fun ε : ℝ =>
      if h : 0 ≤ ε ∧ ε ≤ 1 then 1 - qBlock k (Nat.floor (lam / (1 - ε))) hk ε h.1 h.2 else 1)
      (𝓝[<] 1) (𝓝 (∑' m : ℕ, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    -- Pick `M` so the Poisson tail `∑_{m ≥ M} e^{-λ} λ^m / m! < η / 4`
    have htail_tend : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)))
        atTop (𝓝 1) := hpois_sum.tendsto_sum_nat
    obtain ⟨M, hM⟩ := ((tendsto_order.mp htail_tend).1 (1 - η / 4) (by linarith) |> Filter.eventually_atTop.mp)
    have hM_pois : 1 - η / 4 < ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) := hM M le_rfl
    -- Finite sum of Binomial PMFs up to `M` converges to finite sum of Poisson PMFs up to `M`
    have hfin_pmf : Tendsto (fun ε : ℝ =>
        ∑ m ∈ Finset.range M, ((Nat.floor (lam / (1 - ε))).choose m : ℝ) * (1 - ε) ^ m * ε ^ (Nat.floor (lam / (1 - ε)) - m))
        (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)))) :=
      tendsto_finset_sum' _ _ _ fun m _ => binom_pmf_tendsto_poisson hlam m
    have hfin_span : Tendsto (fun ε : ℝ =>
        ∑ m ∈ Finset.range M, (((Nat.floor (lam / (1 - ε))).choose m : ℝ) * (1 - ε) ^ m * ε ^ (Nat.floor (lam / (1 - ε)) - m)) * pSpan k m hk)
        (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk)) :=
      tendsto_finset_sum' _ _ _ fun m _ => (binom_pmf_tendsto_poisson hlam m).mul_const _
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 ≤ ε ∧ ε ≤ 1 ∧ M ≤ Nat.floor (lam / (1 - ε)) := by
      have h0 : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε :=
        (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
      have hp : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝[<] 1) (𝓝 0) := by
        have h : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 1 := by fun_prop
        simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      have hM' : ∀ᶠ ε : ℝ in 𝓝[<] 1, lam / (M + 1 : ℝ) > 1 - ε :=
        (tendsto_order.mp hp).2 (lam / (M + 1 : ℝ)) (by positivity)
      filter_upwards [h0, hM', self_mem_nhdsWithin] with ε hε0 hεM hε1
      refine ⟨hε0.le, hε1.le, Nat.le_floor ?_⟩
      have hpos : 0 < 1 - ε := sub_pos.mpr hε1
      rw [le_div_iff₀ hpos]
      have hlt := (lt_div_iff₀ (show (0 : ℝ) < (M + 1 : ℝ) by positivity)).mp hεM
      nlinarith
    have hev2 := (Metric.tendsto_nhds.mp hfin_pmf) (η / 4) (by linarith)
    have hev3 := (Metric.tendsto_nhds.mp hfin_span) (η / 4) (by linarith)
    filter_upwards [hev1, hev2, hev3] with ε ⟨hε0, hε1, hMle⟩ hpmf_close hspan_close
    simp only [hε0, hε1, and_self, ↓reduceDIte]
    rw [one_sub_qBlock_eq_binom hk hε0 hε1]
    set b := Nat.floor (lam / (1 - ε))
    -- Split both `∑_{m=0}^b` and `tsum` at `M`!
    have hbinom_tot : ∑ m ∈ Finset.range (b + 1), ((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) = 1 := by
      have h := add_pow (1 - ε) ε b
      simp only [sub_add_cancel, one_pow] at h
      calc ∑ m ∈ Finset.range (b + 1), ((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m))
          = ∑ m ∈ Finset.range (b + 1), (1 - ε) ^ m * ε ^ (b - m) * (b.choose m : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = 1 := h.symm
    have hsub : Finset.range M ⊆ Finset.range (b + 1) := Finset.range_mono (by omega)
    have hbinom_tail : ∑ m ∈ Finset.range (b + 1) \ Finset.range M,
        (((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) * pSpan k m hk) ≤ η / 2 := by
      have hle1 : ∑ m ∈ Finset.range (b + 1) \ Finset.range M,
          (((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) * pSpan k m hk) ≤
          ∑ m ∈ Finset.range (b + 1) \ Finset.range M, ((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) := by
        apply Finset.sum_le_sum; intro m _
        have hnn : 0 ≤ (b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m) := by
          have : 0 ≤ 1 - ε := by linarith
          positivity
        nlinarith [pSpan_le_one k m hk]
      have hsum_split := Finset.sum_sdiff hsub (f := fun m => (b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m))
      rw [hbinom_tot] at hsum_split
      rw [Real.dist_eq] at hpmf_close
      have := (abs_lt.mp hpmf_close).1
      linarith
    have hbinom_tail_nn : 0 ≤ ∑ m ∈ Finset.range (b + 1) \ Finset.range M,
        (((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) * pSpan k m hk) :=
      Finset.sum_nonneg fun m _ => by
        have : 0 ≤ 1 - ε := by linarith
        have := pSpan_nonneg k m hk
        positivity
    have hpois_tail : (∑' m : ℕ, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk) -
        ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk ≤ η / 4 := by
      have h1 : (∑' m : ℕ, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk) -
          ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk =
          ∑' m : ℕ, Real.exp (-lam) * (lam ^ (m + M) / ((m + M).factorial : ℝ)) * pSpan k (m + M) hk := by
        rw [← hterm_summable.sum_add_tsum_nat_add M]; ring
      have h2 : (∑' m : ℕ, Real.exp (-lam) * (lam ^ (m + M) / ((m + M).factorial : ℝ)) * pSpan k (m + M) hk) ≤
          ∑' m : ℕ, Real.exp (-lam) * (lam ^ (m + M) / ((m + M).factorial : ℝ)) := by
        apply Summable.tsum_le_tsum _ (hterm_summable.comp_injective (add_left_injective M))
          (hpois_sum.summable.comp_injective (add_left_injective M))
        intro m
        have hnn : 0 ≤ Real.exp (-lam) * (lam ^ (m + M) / ((m + M).factorial : ℝ)) := by positivity
        have hle1 : pSpan k (m + M) hk ≤ 1 := pSpan_le_one k (m + M) hk
        exact mul_le_of_le_one_right hnn hle1
      have h3 : (∑' m : ℕ, Real.exp (-lam) * (lam ^ (m + M) / ((m + M).factorial : ℝ))) =
          1 - ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) := by
        have := hpois_sum.summable.sum_add_tsum_nat_add M
        rw [hpois_sum.tsum_eq] at this
        linarith
      linarith
    have hpois_tail_nn : 0 ≤ (∑' m : ℕ, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk) -
        ∑ m ∈ Finset.range M, Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan k m hk := by
      have := hterm_summable.sum_le_tsum (Finset.range M) (fun m _ => by
        have := pSpan_nonneg k m hk; positivity)
      linarith
    have hsum_split := Finset.sum_sdiff hsub
      (f := fun m => ((b.choose m : ℝ) * (1 - ε) ^ m * ε ^ (b - m)) * pSpan k m hk)
    rw [Real.dist_eq] at hspan_close ⊢
    rw [abs_lt] at hspan_close ⊢
    constructor <;> linarith
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hmain
  unfold qPois
  apply hsub.congr'
  filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hε0 hε1
  have hε1' : ε < 1 := hε1
  simp only [hε0.le, hε1'.le, and_self, ↓reduceDIte, sub_sub_cancel]

/-- **Theorem 7 (Part 2, `thm:deterministic`): Poisson high-erasure limit for `s = 2` (`k_2 = 10`, `adv_2 = 5`).**
For every `λ > 0`, `5 * (1 - q_10^Pois(λ)) / (λ * (1 + q_10^Pois(λ)))` is a lower bound on
`liminf_{ε → 1⁻} detCapacity ε / (1 - ε)` (stated as: for every `r < 5*(1 - q_10^Pois(λ))/(λ*(1 + q_10^Pois(λ)))`,
eventually `r < detCapacity ε / (1 - ε)` as `ε → 1⁻`). -/
theorem detCapacity_poisson_liminf {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr : r < 5 * (1 - qPois 10 (by omega) lam) / (lam * (1 + qPois 10 (by omega) lam))) :
    ∀ᶠ ε : ℝ in 𝓝[<] 1,
      ∃ (hε : 0 ≤ ε) (hε' : ε ≤ 1), r < detCapacity ε hε hε' / (1 - ε) := by
  have hk2 : specK 2 = 10 := by decide
  have hadv2 : specAdv 2 = 5 := by decide
  have hq_tend := qBlock_tendsto_qPois (k := 10) (by omega) hlam
  have hb_mul : Tendsto (fun ε : ℝ => (Nat.floor (lam / (1 - ε)) : ℝ) * (1 - ε)) (𝓝[<] 1) (𝓝 lam) := by
    have hp : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝[<] 1) (𝓝 0) := by
      have h : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 1 := by fun_prop
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hp) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < 1 - ε := sub_pos.mpr hε
      have hfl : lam / (1 - ε) - 1 < (Nat.floor (lam / (1 - ε)) : ℝ) := Nat.sub_one_lt_floor _
      have := mul_le_mul_of_nonneg_right hfl.le hpos.le
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < 1 - ε := sub_pos.mpr hε
      have hfl : (Nat.floor (lam / (1 - ε)) : ℝ) ≤ lam / (1 - ε) := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hpos).mp hfl
  have hqP_nn : 0 ≤ qPois 10 (by omega) lam := by
    unfold qPois
    have hpois_sum : HasSum (fun m : ℕ => Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ))) 1 :=
      hasSum_poisson_one lam
    have hterm_summable : Summable (fun m : ℕ => Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) * pSpan 10 m (by omega)) :=
      Summable.of_nonneg_of_le (fun m => by have := pSpan_nonneg 10 m (by omega); positivity)
        (fun m => by
          have := pSpan_le_one 10 m (by omega)
          have hnn : 0 ≤ Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) := by positivity
          nlinarith)
        hpois_sum.summable
    have hle := Summable.tsum_le_tsum (fun m => by
        have := pSpan_le_one 10 m (by omega)
        have hnn : 0 ≤ Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ)) := by positivity
        nlinarith) hterm_summable hpois_sum.summable
    rw [hpois_sum.tsum_eq] at hle; linarith
  have hden_pos : lam * (1 + qPois 10 (by omega) lam) ≠ 0 := by positivity
  have hratio_tend : Tendsto (fun ε : ℝ =>
      let q := if h : 0 ≤ ε ∧ ε ≤ 1 then qBlock 10 (Nat.floor (lam / (1 - ε))) (by omega) ε h.1 h.2 else 0
      (5 * (1 - q)) / (((Nat.floor (lam / (1 - ε)) : ℝ) * (1 - ε)) * (1 + q)))
      (𝓝[<] 1) (𝓝 (5 * (1 - qPois 10 (by omega) lam) / (lam * (1 + qPois 10 (by omega) lam)))) := by
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub hq_tend)).div
      (hb_mul.mul (tendsto_const_nhds.add hq_tend)) hden_pos
  have hev_r := (tendsto_order.mp hratio_tend).1 r hr
  have hev_b : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε ∧ 10 ≤ Nat.floor (lam / (1 - ε)) := by
    have h0 : ∀ᶠ ε : ℝ in 𝓝[<] 1, 0 < ε :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have hp : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝[<] 1) (𝓝 0) := by
      have h : ContinuousAt (fun ε : ℝ => (1 : ℝ) - ε) 1 := by fun_prop
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    have h10 : ∀ᶠ ε : ℝ in 𝓝[<] 1, lam / 11 > 1 - ε :=
      (tendsto_order.mp hp).2 (lam / 11) (by positivity)
    filter_upwards [h0, h10, self_mem_nhdsWithin] with ε hε0 hε10 hε1
    refine ⟨hε0, Nat.le_floor ?_⟩
    have hpos : 0 < 1 - ε := sub_pos.mpr hε1
    push_cast
    rw [le_div_iff₀ hpos]
    have hlt := (lt_div_iff₀ (show (0 : ℝ) < 11 by norm_num)).mp hε10
    nlinarith
  filter_upwards [hev_r, hev_b, self_mem_nhdsWithin] with ε hrl ⟨hε0, hb10⟩ hε1
  have hε1' : ε < 1 := hε1
  refine ⟨hε0.le, hε1'.le, ?_⟩
  have hle := detSpecRate_le_detCapacity hε0 hε1' 2 (Nat.floor (lam / (1 - ε))) (by rw [hk2]; exact hb10)
  have hpos : 0 < 1 - ε := sub_pos.mpr hε1'
  have hdiv : detSpecRate 2 (Nat.floor (lam / (1 - ε))) ε hε0.le hε1'.le / (1 - ε) ≤
      detCapacity ε hε0.le hε1'.le / (1 - ε) :=
    div_le_div_of_nonneg_right hle hpos.le
  refine lt_of_lt_of_le ?_ hdiv
  simp only [hε0.le, hε1'.le, and_self, ↓reduceDIte] at hrl
  unfold detSpecRate
  have hq_eq : qBlock (specK 2) (Nat.floor (lam / (1 - ε))) (specK_ge_one 2) ε hε0.le hε1'.le =
      qBlock 10 (Nat.floor (lam / (1 - ε))) (by omega) ε hε0.le hε1'.le := by
    simp only [hk2]
  rw [hq_eq, hadv2]
  convert hrl using 1
  rw [div_div]; push_cast; ring

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
