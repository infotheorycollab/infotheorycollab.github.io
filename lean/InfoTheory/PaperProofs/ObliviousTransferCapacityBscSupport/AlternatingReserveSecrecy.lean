import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveProtocol
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.LinearDeficitAnalytic

/-!
# Alternating-Reserve Achievability: Coupling, Privacy, and Main Theorems

Completes the formal proof of:
- **Theorem 1 (`thm:achiev`)**: Alternating-reserve achievability for both passive OT capacity
  and `0`-position-label capacity:
  `R < h(p) - (h(d_m) + 2 d_m) / (m (1 - 2 d_m))` is achievable (for every `m ≥ 1` with `d_m ≤ 1/4`).
- **Corollary 1 (`cor:linear-deficit`)**: Linear deficit `h(p) - c* p + o(p)`.
- **Corollary 2 (`cor:lab-tight`)**: First-order characterization `R_lab(p) = h(p) - Θ(p)`
  with `p ≤ h(p) - R_lab(p) ≤ (c* + o(1)) p`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

namespace ARParams

/-! ### Part 1: Ideal Execution, Good-Decoding Event, and Coupling Lemma -/

/-- Extract the `N` noise blocks of length `m` from `e : Fin P.n → Bool`. -/
def eBlocks (P : ARParams) (e : Fin P.n → Bool) : Fin P.N → Fin P.m → Bool :=
  fun i u =>
    have hlt : i.1 * P.m + u.1 < P.n := by
      have hi1 : i.1 + 1 ≤ P.N := i.2
      have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
      have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le (lt_of_lt_of_le h2 h1) P.Nm_le_n
    e ⟨i.1 * P.m + u.1, hlt⟩

/-- Full received blocks `yBlocksFull = ra.1 ⊕ eBlocks e`. -/
def yBlocksFull (P : ARParams) (ra : P.toProtocol.RA) (e : Fin P.n → Bool) :
    Fin P.N → Fin P.m → Bool :=
  fun i u => xor (ra.1 i u) (P.eBlocks e i u)

/-- Ideal tree execution signal on block `i`. -/
noncomputable def idealSig (P : ARParams) (b : Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool)
    (i : Fin P.N) : TreeSignal P.hd P.K P.root :=
  idealBlockExec P.hd P.K P.root b true (P.eBlocks e i) (rb i)

/-- Ideal active-block indicator at check `c`. -/
noncomputable def idealActive (P : ARParams) (b : Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool)
    (c : TreeCheckIdx P.hd P.K P.root) (i : Fin P.N) : Bool :=
  reachesFromStops (stopsOfSignal (P.idealSig b rb e i)) c

/-- Ideal parity error vector at check `c` (masked to active blocks). -/
noncomputable def idealErrVec (P : ARParams) (b : Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool)
    (c : TreeCheckIdx P.hd P.K P.root) (i : Fin P.N) : Bool :=
  if P.idealActive b rb e c i = true then dotF2 (checkVec c) (P.eBlocks e i) else false

/-- **Good-decoding event** `GoodDec`: at every check `t` tested by `b`, the ideal parity error
    vector lies in the Slepian-Wolf typical set and has no hash collision with any other
    typical vector under `Ms t = ra.2.1 t`. Depends ONLY on `(b, ra.2.1, rb, e)`. -/
def GoodDec (P : ARParams) (b : Bool)
    (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (rb : P.toProtocol.RB) (e : Fin P.n → Bool) : Prop :=
  ∀ t : Fin P.M,
    let c := P.checks.get t
    b = checkTester c →
    P.idealErrVec b rb e c ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c) ∧
    ∀ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
      v ≠ P.idealErrVec b rb e c →
      linHash (Ms t) v ≠ linHash (Ms t) (P.idealErrVec b rb e c)

/-- **Good-drop event** `GoodDrop`: at most `Dmax` blocks are dropped in the ideal execution. -/
def GoodDrop (P : ARParams) (b : Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool) : Prop :=
  ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (P.idealSig b rb e i) = none))).length ≤
    P.Dmax

/-- Transcript prefix monotonicity: `execPrefix` at step `k₂ ≥ k₁` agrees with step `k₁` on
    all indices `< k₁`. -/
lemma execPrefix_pi_mono (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) :
    ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.toProtocol.numSteps)
      (idx : ℕ) (hidx : idx < k₁),
      (P.toProtocol.execPrefix s0 s1 b ra rb e k₂ hk₂).2.2 ⟨idx, lt_of_lt_of_le hidx hk₁⟩ =
        (P.toProtocol.execPrefix s0 s1 b ra rb e k₁ (le_trans hk₁ hk₂)).2.2 ⟨idx, hidx⟩ := by
  intro k₁ k₂ hk₁ hk₂ idx hidx
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; rfl
    · have hk₁' : k₁ ≤ k₂ := by omega
      have hlt : idx < k₂ := lt_of_lt_of_le hidx hk₁'
      rw [PassiveOTProtocol.execPrefix]
      dsimp only
      cases P.toProtocol.stepKind ⟨k₂, hk₂⟩ <;>
        simp only [dif_pos hlt] <;>
        exact ih hk₁' (Nat.le_of_succ_le hk₂)

/-- `matricesFromPrefix` at any `k ≥ N * m + 1` returns `ra.2.1`. -/
lemma toProtocol_matricesFromPrefix (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (k : ℕ) (hk1 : P.N * P.m + 1 ≤ k) (hk2 : k ≤ P.toProtocol.numSteps) :
    P.matricesFromPrefix (P.toProtocol.execPrefix s0 s1 b ra rb e k hk2).2.2 = ra.2.1 := by
  unfold matricesFromPrefix
  rw [dif_pos (by omega : P.N * P.m < k)]
  have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (P.N * P.m + 1) k hk1 hk2 (P.N * P.m) (Nat.lt_succ_self _)
  rw [hmono]
  have hstep : P.toProtocol.stepKind ⟨P.N * P.m, by dsimp only [toProtocol]; omega⟩ = .aliceMsg := by
    dsimp only [toProtocol]; rw [dif_neg (lt_irrefl _), if_pos rfl]
  rw [PassiveOTProtocol.execPrefix]; dsimp only
  rw [hstep]; dsimp only
  rw [dif_neg (lt_irrefl _)]
  dsimp only [toProtocol]
  rw [if_pos rfl]

/-- `yBlocksFromPrev` at any `k ≥ N * m` equals `P.yBlocksFull ra e`. -/
lemma toProtocol_yBlocksFromPrev (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (k : ℕ) (hk1 : P.N * P.m ≤ k) (hk2 : k ≤ P.toProtocol.numSteps) :
    P.yBlocksFromPrev (P.toProtocol.execPrefix s0 s1 b ra rb e k hk2).2.1 = P.yBlocksFull ra e := by
  funext i u
  unfold yBlocksFromPrev yBlocksFull eBlocks
  have hafter := (P.toProtocol_execPrefix_after_channel s0 s1 b ra rb e k hk1 hk2).2
  rw [hafter]
  have hlt_Nm : i.1 * P.m + u.1 < P.N * P.m := by
    have hi1 : i.1 + 1 ≤ P.N := i.2
    have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
    have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h2 h1
  have hch := (P.toProtocol_execPrefix_channelUses s0 s1 b ra rb e (P.N * P.m) le_rfl).2
    ⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩
  dsimp only
  rw [hch, dif_pos hlt_Nm]
  simp only [Option.getD_some]
  congr 1
  · have hdiv : (i.1 * P.m + u.1) / P.m = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt u.2, zero_add]
    have hmod : (i.1 * P.m + u.1) % P.m = u.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
    have hi_eq : (⟨(i.1 * P.m + u.1) / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt_Nm (mul_comm P.N P.m))⟩ : Fin P.N) = i :=
      Fin.ext hdiv
    have hu_eq : (⟨(i.1 * P.m + u.1) % P.m, Nat.mod_lt _ P.hm_pos⟩ : Fin P.m) = u := Fin.ext hmod
    exact congr (congrArg ra.1 hi_eq) hu_eq

/-- Linearity of `linHash`: `linHash M (x ⊕ y) = linHash M x ⊕ linHash M y`. -/
lemma linHash_xor {r n : ℕ} (M : Fin r → Fin n → Bool) (x y : Fin n → Bool) (row : Fin r) :
    linHash M (fun j => xor (x j) (y j)) row = xor (linHash M x row) (linHash M y row) := by
  unfold linHash
  exact dotF2_xor_right (M row) x y

/-- **Coupling Lemma**: On `GoodDec b ra.2.1 rb e`, the real protocol's stop bits match the
    ideal execution's stop bits at EVERY check `c` and EVERY block `i`! -/
theorem real_eq_ideal_on_GoodDec (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (hgood : P.GoodDec b ra.2.1 rb e) :
    ∀ (i : Fin P.N) (c : TreeCheckIdx P.hd P.K P.root),
      P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) i c =
        stopsOfSignal (P.idealSig b rb e i) c := by
  -- Prove by induction on t ≤ P.M that at prefix length k_t = N*m + 1 + 2*t:
  -- (1) stopsFromPrefix agrees with ideal on all t' < t
  -- (2) hashFromPrefix agrees with ideal checkHash on all t' < t
  have hind : ∀ (t : ℕ) (ht : t ≤ P.M),
      let k := P.N * P.m + 1 + 2 * t
      let pi := (P.toProtocol.execPrefix s0 s1 b ra rb e k (by dsimp only [toProtocol]; omega)).2.2
      (∀ (t' : Fin P.M), t'.1 < t → ∀ i : Fin P.N,
        P.stopsFromPrefix pi i (P.checks.get t') =
          stopsOfSignal (P.idealSig b rb e i) (P.checks.get t')) ∧
      (∀ (t' : Fin P.M), t'.1 < t →
        let c' := P.checks.get t'
        P.hashFromPrefix pi t' =
          linHash (ra.2.1 t') (fun j => if P.idealActive b rb e c' j = true then dotF2 (checkVec c') (ra.1 j) else false)) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun t' h => absurd h (Nat.not_lt_zero _), fun t' h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      have ht_lt : t < P.M := ht
      have hih := ih (Nat.le_of_succ_le ht)
      set tFin : Fin P.M := ⟨t, ht_lt⟩
      set c : TreeCheckIdx P.hd P.K P.root := P.checks.get tFin
      set k0 := P.N * P.m + 1 + 2 * t
      set k1 := k0 + 1
      set k2 := k0 + 2
      have hk0_le : k0 ≤ P.toProtocol.numSteps := by dsimp only [k0, toProtocol]; omega
      have hk1_le : k1 ≤ P.toProtocol.numSteps := by dsimp only [k1, k0, toProtocol]; omega
      have hk2_le : k2 ≤ P.toProtocol.numSteps := by dsimp only [k2, k0, toProtocol]; omega
      set pi0 := (P.toProtocol.execPrefix s0 s1 b ra rb e k0 hk0_le).2.2
      set pi1 := (P.toProtocol.execPrefix s0 s1 b ra rb e k1 hk1_le).2.2
      set pi2 := (P.toProtocol.execPrefix s0 s1 b ra rb e k2 hk2_le).2.2
      -- Step k0 is Alice's checkHash for tFin
      have hstep0 : P.toProtocol.stepKind ⟨k0, hk1_le⟩ = .aliceMsg := by
        dsimp only [toProtocol, k0]
        rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [if_pos (by omega)]
      -- Step k1 is Bob's bobStops for tFin
      have hstep1 : P.toProtocol.stepKind ⟨k1, hk2_le⟩ = .bobMsg := by
        dsimp only [toProtocol, k1, k0]
        rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [if_neg (by omega)]
      -- Active blocks at c from pi0 match idealActive
      have hact_pi0 : ∀ j : Fin P.N, reachesFromStops (P.stopsFromPrefix pi0 j) c = P.idealActive b rb e c j := by
        intro j
        unfold idealActive
        apply reachesFromStops_congr
        intro c' hc'
        have hpos_c : (checkPos c).1 = t := congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) tFin)
        have hlt_t : (checkPos c').1 < t := by rw [← hpos_c]; exact hc'
        have hc'_eq : c' = P.checks.get (checkPos c') := (checkOrder_get_checkPos c').symm
        rw [hc'_eq]
        exact hih.1 (checkPos c') hlt_t j
      -- Alice's message at k0 is .checkHash tFin (linHash (ra.2.1 tFin) x_ideal)
      have hmsg_k0 : pi1 ⟨k0, Nat.lt_succ_self k0⟩ =
          .checkHash tFin (linHash (ra.2.1 tFin)
            (fun j => if P.idealActive b rb e c j = true then dotF2 (checkVec c) (ra.1 j) else false)) := by
        have hstep_eq : pi1 ⟨k0, Nat.lt_succ_self k0⟩ =
            P.toProtocol.aliceSend ⟨k0, hk1_le⟩ s0 s1 ra pi0 := by
          dsimp only [pi1, pi0, k1]
          simp only [PassiveOTProtocol.execPrefix, hstep0, lt_irrefl, ↓reduceDIte]
        rw [hstep_eq]
        have halice : P.toProtocol.aliceSend ⟨k0, hk1_le⟩ s0 s1 ra pi0 =
            .checkHash tFin (linHash (ra.2.1 tFin)
              (fun j => if reachesFromStops (P.stopsFromPrefix pi0 j) c = true
                then dotF2 (checkVec c) (ra.1 j) else false)) := by
          dsimp only [toProtocol]
          rw [if_neg (by dsimp only [k0]; omega), dif_pos (by dsimp only [k0]; omega)]
          have hdiv : (k0 - (P.N * P.m + 1)) / 2 = t := by dsimp only [k0]; omega
          have hlt_m : (k0 - (P.N * P.m + 1)) / 2 < P.M := by rw [hdiv]; exact ht_lt
          rw [dif_pos hlt_m]
          have hfin_t : (⟨(k0 - (P.N * P.m + 1)) / 2, hlt_m⟩ : Fin P.M) = tFin := Fin.ext hdiv
          rw [hfin_t]
        rw [halice]
        congr 1; congr 1; funext j; rw [hact_pi0 j]
      -- On pi1: stopsFromPrefix agrees with pi0 on all t' < t
      have hstops_pi1 : ∀ (t' : Fin P.M), t'.1 < t → ∀ i : Fin P.N,
          P.stopsFromPrefix pi1 i (P.checks.get t') =
            stopsOfSignal (P.idealSig b rb e i) (P.checks.get t') := by
        intro t' ht' i
        have hpos : (checkPos (P.checks.get t')).1 = t'.1 :=
          congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) t')
        have hidx_lt : P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1 < k0 := by
          dsimp only [k0]; omega
        have heq : P.stopsFromPrefix pi1 i (P.checks.get t') = P.stopsFromPrefix pi0 i (P.checks.get t') := by
          unfold stopsFromPrefix
          rw [dif_pos (Nat.lt_succ_of_lt hidx_lt), dif_pos hidx_lt]
          have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e k0 k1 (Nat.le_succ k0) hk1_le
            (P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1) hidx_lt
          dsimp only [pi1, pi0]
          rw [hmono]
        rw [heq]
        exact hih.1 t' ht' i
      -- On pi1: hashFromPrefix agrees with ideal on all t' ≤ t
      have hhash_pi1 : ∀ (t' : Fin P.M), t'.1 ≤ t →
          let c' := P.checks.get t'
          P.hashFromPrefix pi1 t' =
            linHash (ra.2.1 t') (fun j => if P.idealActive b rb e c' j = true then dotF2 (checkVec c') (ra.1 j) else false) := by
        intro t' ht'
        dsimp only
        rcases lt_or_eq_of_le ht' with hlt | heq
        · have hidx_lt : P.N * P.m + 1 + 2 * t'.1 < k0 := by dsimp only [k0]; omega
          have heq_h : P.hashFromPrefix pi1 t' = P.hashFromPrefix pi0 t' := by
            unfold hashFromPrefix
            rw [dif_pos (Nat.lt_succ_of_lt hidx_lt), dif_pos hidx_lt]
            have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e k0 k1 (Nat.le_succ k0) hk1_le
              (P.N * P.m + 1 + 2 * t'.1) hidx_lt
            dsimp only [pi1, pi0]
            rw [hmono]
          rw [heq_h]
          exact hih.2 t' hlt
        · have ht'_eq : t' = tFin := Fin.ext heq
          subst ht'_eq
          have hlt_k1 : P.N * P.m + 1 + 2 * tFin.1 < k1 := Nat.lt_succ_self k0
          unfold hashFromPrefix
          rw [dif_pos hlt_k1]
          have hpi_eq : pi1 ⟨P.N * P.m + 1 + 2 * tFin.1, hlt_k1⟩ =
              .checkHash tFin (linHash (ra.2.1 tFin)
                (fun j => if P.idealActive b rb e c j = true then dotF2 (checkVec c) (ra.1 j) else false)) := hmsg_k0
          rw [hpi_eq]; dsimp only; rw [dif_pos rfl]
      -- On pi1: bobDecodedParities decodes idealErrVec for ALL c' with checkPos c' ≤ t and b = checkTester c'!
      have hdec_pi1 : ∀ (i : Fin P.N) (c' : TreeCheckIdx P.hd P.K P.root),
          (checkPos c').1 ≤ t → b = checkTester c' →
          P.bobDecodedParities b (P.yBlocksFull ra e) pi1 i c' = P.idealErrVec b rb e c' i := by
        intro i c' hc' htest
        unfold bobDecodedParities
        rw [if_pos htest]
        set t' := checkPos c'
        have hc'_get : c' = P.checks.get t' := (checkOrder_get_checkPos c').symm
        -- reachesFromStops (stopsFromPrefix pi1 j) c' = idealActive b rb e c' j
        have hact' : (fun j => reachesFromStops (P.stopsFromPrefix pi1 j) c') = P.idealActive b rb e c' := by
          funext j
          unfold idealActive
          apply reachesFromStops_congr
          intro c'' hc''
          have hlt'' : (checkPos c'').1 < t := lt_of_lt_of_le hc'' hc'
          have hc''_get : c'' = P.checks.get (checkPos c'') := (checkOrder_get_checkPos c'').symm
          rw [hc''_get]
          exact hstops_pi1 (checkPos c'') hlt'' j
        have hMs : P.matricesFromPrefix pi1 = ra.2.1 :=
          P.toProtocol_matricesFromPrefix s0 s1 b ra rb e k1 (by dsimp only [k1, k0]; omega) hk1_le
        have hh' : P.hashFromPrefix pi1 t' =
            linHash (ra.2.1 t') (fun j => if P.idealActive b rb e c' j = true then dotF2 (checkVec c') (ra.1 j) else false) := by
          have := hhash_pi1 t' hc'
          rwa [← hc'_get] at this
        -- Syndrome equals linHash (ra.2.1 t') (idealErrVec b rb e c')!
        have hsynd : (fun row => xor (P.hashFromPrefix pi1 t' row)
            (linHash (P.matricesFromPrefix pi1 t')
              (fun j => if reachesFromStops (P.stopsFromPrefix pi1 j) c' = true
                then dotF2 (checkVec c') (P.yBlocksFull ra e j) else false) row)) =
            linHash (ra.2.1 t') (P.idealErrVec b rb e c') := by
          funext row
          have hact_pt : (fun j => if reachesFromStops (P.stopsFromPrefix pi1 j) c' = true
              then dotF2 (checkVec c') (P.yBlocksFull ra e j) else false) =
              (fun j => if P.idealActive b rb e c' j = true
              then dotF2 (checkVec c') (P.yBlocksFull ra e j) else false) :=
            funext fun j => by rw [congrFun hact' j]
          rw [hMs, hh', hact_pt, ← linHash_xor]
          congr 1
          funext j
          unfold idealErrVec yBlocksFull
          by_cases hja : P.idealActive b rb e c' j = true
          · rw [if_pos hja, if_pos hja, if_pos hja, dotF2_xor_right]
            cases dotF2 (checkVec c') (ra.1 j) <;> cases dotF2 (checkVec c') (P.eBlocks e j) <;> rfl
          · rw [if_neg hja, if_neg hja, if_neg hja]; rfl
        change swDecode (checkQ c') (P.threshOf t')
          (fun j => reachesFromStops (P.stopsFromPrefix pi1 j) c')
          (P.matricesFromPrefix pi1 t')
          (fun row => xor (P.hashFromPrefix pi1 t' row)
            (linHash (P.matricesFromPrefix pi1 t')
              (fun j => if reachesFromStops (P.stopsFromPrefix pi1 j) c' = true
                then dotF2 (checkVec c') (P.yBlocksFull ra e j) else false) row)) i = _
        rw [hsynd, hMs, hact']
        have hg := hgood t' (by rwa [← hc'_get])
        rw [← hc'_get] at hg
        have hsw := swDecode_eq_of_unique hg.1 (fun e' he' hcoll => by
          by_contra hne; exact hg.2 e' he' hne hcoll)
        exact congrFun hsw i
      -- Therefore Bob's message at k1 sends the EXACT ideal stops at c!
      have hmsg_k1 : pi2 ⟨k1, Nat.lt_succ_self k1⟩ =
          .bobStops (fun i => stopsOfSignal (P.idealSig b rb e i) c) := by
        dsimp only [pi2, k2]
        rw [PassiveOTProtocol.execPrefix]; dsimp only
        rw [hstep1]; dsimp only
        rw [dif_neg (lt_irrefl _)]
        dsimp only [toProtocol, k1, k0]
        have hdiv : (P.N * P.m + 1 + 2 * t + 1 - (P.N * P.m + 1)) / 2 = t := by omega
        simp only [hdiv, dif_pos ht_lt]
        congr 1; funext i
        have hy := P.toProtocol_yBlocksFromPrev s0 s1 b ra rb e k1 (by dsimp only [k1, k0]; omega) hk1_le
        change stopsOfSignal (idealBlockExecFromParities P.hd P.K P.root b true
          (P.bobDecodedParities b (P.yBlocksFromPrev (P.toProtocol.execPrefix s0 s1 b ra rb e k1 hk1_le).2.1) pi1 i) (rb i)) c = _
        rw [hy]
        unfold idealSig
        rw [← idealBlockExecFromParities_eq P.hd P.K P.root b true (P.eBlocks e i) (rb i)]
        apply stopsOfSignal_idealBlockExecFromParities_congr
        intro c' hc' htest hreach
        have hpos_c : (checkPos c).1 = t := congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) tFin)
        rw [hdec_pi1 i c' (by rw [← hpos_c]; exact hc') htest]
        unfold idealErrVec idealActive idealSig
        rw [← idealBlockExecFromParities_eq P.hd P.K P.root b true (P.eBlocks e i) (rb i)]
        rw [if_pos hreach]
      -- Finish induction step for k2 = N*m + 1 + 2*(t+1)
      constructor
      · intro t' ht' i
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | heq
        · have hpos : (checkPos (P.checks.get t')).1 = t'.1 :=
            congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) t')
          have hidx_lt : P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1 < k1 := by
            dsimp only [k1, k0]; omega
          have heq_s : P.stopsFromPrefix pi2 i (P.checks.get t') = P.stopsFromPrefix pi1 i (P.checks.get t') := by
            have hlt2 : P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1 < k2 := Nat.lt_succ_of_lt hidx_lt
            dsimp only [stopsFromPrefix]
            rw [dif_pos hlt2, dif_pos hidx_lt]
            have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e k1 k2 (Nat.le_succ k1) hk2_le
              (P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1) hidx_lt
            have hpi_eq : pi2 ⟨P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1, hlt2⟩ =
                pi1 ⟨P.N * P.m + 1 + 2 * (checkPos (P.checks.get t')).1 + 1, hidx_lt⟩ := hmono
            rw [hpi_eq]
          change P.stopsFromPrefix pi2 i (P.checks.get t') = _
          rw [heq_s]
          exact hstops_pi1 t' hlt i
        · have ht'_eq : t' = tFin := Fin.ext heq
          subst ht'_eq
          have hpos : (checkPos c).1 = t :=
            congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) tFin)
          have hidx_eq : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 = k1 := by dsimp only [k1, k0]; omega
          have hidx_lt2 : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < k2 := by omega
          change P.stopsFromPrefix pi2 i c = _
          dsimp only [stopsFromPrefix]; rw [dif_pos hidx_lt2]
          have hfin : (⟨P.N * P.m + 1 + 2 * (checkPos c).1 + 1, hidx_lt2⟩ : Fin k2) =
              ⟨k1, Nat.lt_succ_self k1⟩ := Fin.ext hidx_eq
          have hpi_eq : pi2 ⟨P.N * P.m + 1 + 2 * (checkPos c).1 + 1, hidx_lt2⟩ =
              .bobStops (fun i => stopsOfSignal (P.idealSig b rb e i) c) := by rw [hfin, hmsg_k1]
          rw [hpi_eq]
      · intro t' ht'
        dsimp only
        have hidx_lt : P.N * P.m + 1 + 2 * t'.1 < k1 := by dsimp only [k1, k0]; omega
        have heq_h : P.hashFromPrefix pi2 t' = P.hashFromPrefix pi1 t' := by
          have hlt2 : P.N * P.m + 1 + 2 * t'.1 < k2 := Nat.lt_succ_of_lt hidx_lt
          dsimp only [hashFromPrefix]
          rw [dif_pos hlt2, dif_pos hidx_lt]
          have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e k1 k2 (Nat.le_succ k1) hk2_le
            (P.N * P.m + 1 + 2 * t'.1) hidx_lt
          have hpi_eq : pi2 ⟨P.N * P.m + 1 + 2 * t'.1, hlt2⟩ =
              pi1 ⟨P.N * P.m + 1 + 2 * t'.1, hidx_lt⟩ := hmono
          rw [hpi_eq]
        change P.hashFromPrefix pi2 t' = _
        rw [heq_h]
        exact hhash_pi1 t' (Nat.lt_succ_iff.mp ht')
  -- Specialize to t = P.M and lift from k_M = N*m + 1 + 2*M to numSteps = k_M + 1
  intro i c
  have hM := (hind P.M le_rfl).1 (checkPos c) (checkPos c).2 i
  have hc_get : P.checks.get (checkPos c) = c := checkOrder_get_checkPos c
  rw [hc_get] at hM
  rw [← hM]
  unfold PassiveOTProtocol.Piof stopsFromPrefix
  have hidx_lt : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < P.N * P.m + 1 + 2 * P.M := by
    have := (checkPos c).2; dsimp only [M, checks]; omega
  have hlt_num : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < P.toProtocol.numSteps := by
    dsimp only [toProtocol]; omega
  rw [dif_pos hlt_num, dif_pos hidx_lt]
  have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (P.N * P.m + 1 + 2 * P.M) P.toProtocol.numSteps
    (by dsimp only [toProtocol]; omega) le_rfl
    (P.N * P.m + 1 + 2 * (checkPos c).1 + 1) hidx_lt
  rw [hmono]

/-- On `GoodDec`, `signalFromStops (stopsFromPrefix Piof i) = idealSig b rb e i`. -/
lemma real_signal_eq_ideal_on_GoodDec (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (hgood : P.GoodDec b ra.2.1 rb e) (i : Fin P.N) :
    signalFromStops (P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) i) =
      P.idealSig b rb e i := by
  have hfun : P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) i =
      stopsOfSignal (P.idealSig b rb e i) := funext fun c =>
    P.real_eq_ideal_on_GoodDec s0 s1 b ra rb e hgood i c
  rw [hfun, signalFromStops_stopsOfSignal]

/-- On `GoodDec`, Bob recovers `s_b` with ZERO error! -/
lemma real_Shat_eq_on_GoodDec (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (hgood : P.GoodDec b ra.2.1 rb e) :
    P.toProtocol.Shatof s0 s1 b ra rb e = (if b then s1 else s0) := by
  unfold PassiveOTProtocol.Shatof
  dsimp only [toProtocol]
  have hfin := P.toProtocol_Piof_final s0 s1 b ra rb e
  dsimp only at hfin
  change (match P.toProtocol.Piof s0 s1 b ra rb e ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ with
    | ARMsg.final _ _ K0 K1 C0 C1 => fun r => xor (if b then C1 r else C0 r)
        (linHash (if b then K1 else K0) (packMaskedBlocks P.hm_pos
          (fun i => decide (treeSignalLabel (signalFromStops (P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) i)) = some b))
          (fun i u => P.toProtocol.Yof s0 s1 b ra rb e ⟨i.1 * P.m + u.1, _⟩)) r)
    | _ => fun _ => false) = _
  rw [hfin]
  -- Show Zb_hat = Zb (because on Lb, eBlocks e i = 0 by idealBlockExec_zero_error!)
  set pi := P.toProtocol.Piof s0 s1 b ra rb e
  set lab : Fin P.N → Option Bool := fun i => treeSignalLabel (signalFromStops (P.stopsFromPrefix pi i))
  set Lb : Fin P.N → Bool := fun i => decide (lab i = some b)
  have hZb_eq : packMaskedBlocks P.hm_pos Lb
      (fun i u => P.toProtocol.Yof s0 s1 b ra rb e ⟨i.1 * P.m + u.1, by
        have hi1 : i.1 + 1 ≤ P.N := i.2
        have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
        have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le (lt_of_lt_of_le h2 h1) P.Nm_le_n⟩) =
      packMaskedBlocks P.hm_pos Lb ra.1 := by
    funext pos
    unfold packMaskedBlocks
    set blk : Fin P.N := ⟨pos.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.2 (mul_comm P.N P.m))⟩
    set off : Fin P.m := ⟨pos.1 % P.m, Nat.mod_lt pos.1 P.hm_pos⟩
    by_cases hLb : Lb blk = true
    · rw [if_pos hLb, if_pos hLb]
      -- Since Lb blk = true, idealSig has label = some b, so eBlocks e blk = 0!
      have hlab_b : treeSignalLabel (P.idealSig b rb e blk) = some b := by
        have h1 : treeSignalLabel (signalFromStops (P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) blk)) = some b :=
          of_decide_eq_true hLb
        rwa [P.real_signal_eq_ideal_on_GoodDec s0 s1 b ra rb e hgood blk] at h1
      have he_zero : P.eBlocks e blk = fun _ => false := by
        apply idealBlockExec_zero_error P.hd P.K P.root b true (P.eBlocks e blk) (rb blk) _ _ hlab_b
        · intro _
          dsimp only [root, rootNode, PassiveOTProtocol.iidBernoulli]
          exact Finset.prod_pos fun u _ => by
            cases P.eBlocks e blk u <;> simp [ProbDist.bernoulli] <;> linarith [P.hp0, P.hp_half]
        · intro _ _
          dsimp only [root, rootNode, PassiveOTProtocol.iidBernoulli]
          exact Finset.prod_pos fun u _ => by
            cases P.eBlocks e blk u <;> simp [ProbDist.bernoulli] <;> linarith [P.hp0, P.hp_half]
      unfold PassiveOTProtocol.Yof
      have hidx_eq : blk.1 * P.m + off.1 = pos.1 := by
        dsimp only [blk, off]; rw [mul_comm]; exact Nat.div_add_mod pos.1 P.m
      have hlt_blk : blk.1 * P.m + off.1 < P.N * P.m := by rw [hidx_eq]; exact pos.2
      have hX := P.toProtocol_Xof s0 s1 b ra rb e ⟨blk.1 * P.m + off.1, lt_of_lt_of_le hlt_blk P.Nm_le_n⟩
      rw [dif_pos hlt_blk] at hX
      have hdiv : (blk.1 * P.m + off.1) / P.m = blk.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt off.2, zero_add]
      have hmod : (blk.1 * P.m + off.1) % P.m = off.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt off.2]
      have hblk_eq : (⟨(blk.1 * P.m + off.1) / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt_blk (mul_comm P.N P.m))⟩ : Fin P.N) = blk :=
        Fin.ext hdiv
      have hoff_eq : (⟨(blk.1 * P.m + off.1) % P.m, Nat.mod_lt _ P.hm_pos⟩ : Fin P.m) = off := Fin.ext hmod
      have hX' : P.toProtocol.Xof s0 s1 b ra rb e ⟨blk.1 * P.m + off.1, lt_of_lt_of_le hlt_blk P.Nm_le_n⟩ =
          ra.1 blk off := by
        rw [hX]; exact congr (congrArg ra.1 hblk_eq) hoff_eq
      have he' : e ⟨blk.1 * P.m + off.1, lt_of_lt_of_le hlt_blk P.Nm_le_n⟩ = false :=
        congrFun he_zero off
      change xor (P.toProtocol.Xof s0 s1 b ra rb e ⟨blk.1 * P.m + off.1, lt_of_lt_of_le hlt_blk P.Nm_le_n⟩)
        (e ⟨blk.1 * P.m + off.1, lt_of_lt_of_le hlt_blk P.Nm_le_n⟩) = ra.1 blk off
      rw [hX', he', Bool.xor_false]
    · rw [if_neg hLb, if_neg hLb]
  change (fun r => xor (if b then (fun r => xor (s1 r) (linHash ra.2.2.2 (packMaskedBlocks P.hm_pos (fun i => decide (lab i = some true)) ra.1) r)) r
    else (fun r => xor (s0 r) (linHash ra.2.2.1 (packMaskedBlocks P.hm_pos (fun i => decide (lab i = some false)) ra.1) r)) r)
    (linHash (if b then ra.2.2.2 else ra.2.2.1) (packMaskedBlocks P.hm_pos Lb (fun i u => P.toProtocol.Yof s0 s1 b ra rb e ⟨i.1 * P.m + u.1, _⟩)) r)) = _
  rw [hZb_eq]
  cases b <;> funext r <;> simp [Lb]

/-- **Ideal public transcript** `idealPi`: deterministic function of `(s0, s1, ra, sigs)`
    where `sigs : Fin P.N → TreeSignal P.hd P.K P.root`. -/
noncomputable def idealPi (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (ra : P.toProtocol.RA)
    (sigs : Fin P.N → TreeSignal P.hd P.K P.root) :
    Fin P.toProtocol.numSteps → P.toProtocol.MsgT :=
  fun step =>
    if step.1 < P.N * P.m then
      .empty
    else if step.1 = P.N * P.m then
      .matrices ra.2.1
    else if step.1 < P.N * P.m + 1 + 2 * P.M then
      let t_val := (step.1 - (P.N * P.m + 1)) / 2
      if ht : t_val < P.M then
        let t : Fin P.M := ⟨t_val, ht⟩
        let c := P.checks.get t
        if (step.1 - (P.N * P.m + 1)) % 2 = 0 then
          let I_t : Fin P.N → Bool := fun j => reachesFromStops (stopsOfSignal (sigs j)) c
          let x_t : Fin P.N → Bool := fun j => if I_t j = true then dotF2 (checkVec c) (ra.1 j) else false
          .checkHash t (linHash (ra.2.1 t) x_t)
        else
          .bobStops (fun i => stopsOfSignal (sigs i) c)
      else .empty
    else
      let lab : Fin P.N → Option Bool := fun i => treeSignalLabel (sigs i)
      let L0 : Fin P.N → Bool := fun i => decide (lab i = some false)
      let L1 : Fin P.N → Bool := fun i => decide (lab i = some true)
      let Ldrop : Fin P.N → Bool := fun i => decide (lab i = none)
      let dropLen := ((List.finRange P.N).filter (fun i => Ldrop i)).length
      let abort := decide (P.Dmax < dropLen)
      let dropBits := if abort then (fun _ _ => false) else encodeDrop (D_max := P.Dmax) Ldrop ra.1
      let Z0 := packMaskedBlocks P.hm_pos L0 ra.1
      let Z1 := packMaskedBlocks P.hm_pos L1 ra.1
      let C0 : Fin P.ℓ → Bool := fun r => xor (s0 r) (linHash ra.2.2.1 Z0 r)
      let C1 : Fin P.ℓ → Bool := fun r => xor (s1 r) (linHash ra.2.2.2 Z1 r)
      .final abort dropBits ra.2.2.1 ra.2.2.2 C0 C1

/-- On `GoodDec`, `P.toProtocol.Piof s0 s1 b ra rb e = P.idealPi s0 s1 ra (P.idealSig b rb e)`! -/
lemma real_Piof_eq_idealPi_on_GoodDec (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (hgood : P.GoodDec b ra.2.1 rb e) :
    P.toProtocol.Piof s0 s1 b ra rb e = P.idealPi s0 s1 ra (P.idealSig b rb e) := by
  have hstops := P.real_eq_ideal_on_GoodDec s0 s1 b ra rb e hgood
  have hsig := P.real_signal_eq_ideal_on_GoodDec s0 s1 b ra rb e hgood
  funext step
  by_cases h1 : step.1 < P.N * P.m
  · conv_rhs => unfold idealPi; dsimp only; simp only [h1, ↓reduceIte]
    unfold PassiveOTProtocol.Piof
    have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (step.1 + 1) P.toProtocol.numSteps
      (by dsimp only [toProtocol]; omega) le_rfl step.1 (Nat.lt_succ_self _)
    have hsk : P.toProtocol.stepKind ⟨step.1, by dsimp only [toProtocol]; omega⟩ =
        .channelUse ⟨step.1, lt_of_lt_of_le h1 P.Nm_le_n⟩ := by
      dsimp only [toProtocol]; rw [dif_pos h1]
    rw [hmono]; simp only [PassiveOTProtocol.execPrefix, hsk, lt_irrefl, ↓reduceDIte]; rfl
  · conv_rhs => unfold idealPi; dsimp only; simp only [h1, ↓reduceIte]
    by_cases h2 : step.1 = P.N * P.m
    · conv_rhs => simp only [h2, ↓reduceIte]
      unfold PassiveOTProtocol.Piof
      have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (step.1 + 1) P.toProtocol.numSteps
        (by dsimp only [toProtocol]; omega) le_rfl step.1 (Nat.lt_succ_self _)
      have hsk : P.toProtocol.stepKind ⟨step.1, by dsimp only [toProtocol]; omega⟩ = .aliceMsg := by
        dsimp only [toProtocol]; rw [dif_neg h1, if_pos h2]
      have hstep_eq : (P.toProtocol.execPrefix s0 s1 b ra rb e P.toProtocol.numSteps le_rfl).2.2 step =
          P.toProtocol.aliceSend ⟨step.1, by dsimp only [toProtocol]; omega⟩ s0 s1 ra
            (P.toProtocol.execPrefix s0 s1 b ra rb e step.1 (by dsimp only [toProtocol]; omega)).2.2 := by
        rw [hmono]; simp only [PassiveOTProtocol.execPrefix, hsk, lt_irrefl, ↓reduceDIte]
      rw [hstep_eq]
      dsimp only [toProtocol]; rw [if_pos h2]
    · conv_rhs => simp only [h2, ↓reduceIte]
      by_cases h3 : step.1 < P.N * P.m + 1 + 2 * P.M
      · conv_rhs => simp only [h3, ↓reduceIte]
        set t_val := (step.1 - (P.N * P.m + 1)) / 2
        have ht : t_val < P.M := by dsimp only [t_val]; omega
        conv_rhs => simp only [show (step.1 - (P.N * P.m + 1)) / 2 = t_val by rfl, ht, ↓reduceDIte]
        set tFin : Fin P.M := ⟨t_val, ht⟩
        set c := P.checks.get tFin
        by_cases hpar : (step.1 - (P.N * P.m + 1)) % 2 = 0
        · conv_rhs => simp only [hpar, ↓reduceIte]
          unfold PassiveOTProtocol.Piof
          have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (step.1 + 1) P.toProtocol.numSteps
            (by dsimp only [toProtocol]; omega) le_rfl step.1 (Nat.lt_succ_self _)
          rw [hmono, PassiveOTProtocol.execPrefix]; dsimp only
          have hsk : P.toProtocol.stepKind ⟨step.1, by dsimp only [toProtocol]; omega⟩ = .aliceMsg := by
            dsimp only [toProtocol]; rw [dif_neg h1, if_neg h2, if_pos h3, if_pos hpar]
          rw [hsk]; dsimp only
          rw [dif_neg (lt_irrefl _)]
          set pi_pre := (P.toProtocol.execPrefix s0 s1 b ra rb e step.1 (by dsimp only [toProtocol]; omega)).2.2
          dsimp only [toProtocol]
          rw [if_neg h2, dif_pos h3]
          simp only [show (step.1 - (P.N * P.m + 1)) / 2 = t_val by rfl, dif_pos ht]
          congr 1; congr 1; funext j
          have hreach : reachesFromStops (P.stopsFromPrefix pi_pre j) c =
              reachesFromStops (stopsOfSignal (P.idealSig b rb e j)) c := by
            apply reachesFromStops_congr
            intro c' hc'
            have hpos_c : (checkPos c).1 = t_val :=
              congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) tFin)
            have hidx_lt : P.N * P.m + 1 + 2 * (checkPos c').1 + 1 < step.1 := by omega
            have heq_s : P.stopsFromPrefix pi_pre j c' =
                P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b ra rb e) j c' := by
              unfold stopsFromPrefix PassiveOTProtocol.Piof
              rw [dif_pos hidx_lt, dif_pos (lt_trans hidx_lt step.2)]
              have hm := P.execPrefix_pi_mono s0 s1 b ra rb e step.1 P.toProtocol.numSteps
                (le_of_lt step.2) le_rfl (P.N * P.m + 1 + 2 * (checkPos c').1 + 1) hidx_lt
              rw [hm]
            rw [heq_s, hstops j c']
          rw [hreach]
        · conv_rhs => simp only [hpar, ↓reduceIte]
          -- Bob's stop message at step = N*m + 1 + 2*t_val + 1
          have hstep_eq : step.1 = P.N * P.m + 1 + 2 * t_val + 1 := by dsimp only [t_val]; omega
          have hpos_c : (checkPos c).1 = t_val :=
            congrArg Fin.val (checkPos_get (hd := P.hd) (K := P.K) (v := P.root) tFin)
          -- Extract from hstops!
          have hstep_sk : P.toProtocol.stepKind step = .bobMsg := by
            dsimp only [toProtocol]; rw [dif_neg h1, if_neg h2, if_pos h3, if_neg hpar]
          -- Show Piof step is .bobStops s for some s, and by hstops s = stopsOfSignal (idealSig ...) c
          have hmono := P.execPrefix_pi_mono s0 s1 b ra rb e (step.1 + 1) P.toProtocol.numSteps
            (by dsimp only [toProtocol]; omega) le_rfl step.1 (Nat.lt_succ_self _)
          have hform : ∃ s : Fin P.N → Bool, P.toProtocol.Piof s0 s1 b ra rb e step = .bobStops s := by
            unfold PassiveOTProtocol.Piof
            rw [hmono, PassiveOTProtocol.execPrefix]; dsimp only
            have hsk' : P.toProtocol.stepKind ⟨step.1, by dsimp only [toProtocol]; omega⟩ = .bobMsg := hstep_sk
            rw [hsk']; dsimp only
            rw [dif_neg (lt_irrefl _)]
            dsimp only [toProtocol]
            simp only [show (step.1 - (P.N * P.m + 1)) / 2 = t_val by rfl, dif_pos ht]
            exact ⟨_, rfl⟩
          obtain ⟨s, hs⟩ := hform
          rw [hs]; congr 1; funext i
          have hsi := hstops i c
          unfold stopsFromPrefix at hsi
          have hidx_eq : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 = step.1 := by omega
          rw [dif_pos (by omega : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < P.toProtocol.numSteps)] at hsi
          have hfin : (⟨P.N * P.m + 1 + 2 * (checkPos c).1 + 1, by omega⟩ : Fin P.toProtocol.numSteps) = step :=
            Fin.ext hidx_eq
          rw [hfin, hs] at hsi
          exact hsi
      · conv_rhs => simp only [h3, ↓reduceIte]
        -- Final step: step.1 = N*m + 1 + 2*M
        have hstep_eq : step.1 = P.N * P.m + 1 + 2 * P.M := by
          have := step.2; dsimp only [toProtocol] at this; omega
        have hfin_eq : step = ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ := Fin.ext hstep_eq
        rw [hfin_eq]
        have hfin := P.toProtocol_Piof_final s0 s1 b ra rb e
        dsimp only at hfin
        rw [hfin]
        simp_rw [hsig]
        rfl

/-! ### Part 2: Distribution of `eBlocks` and Exponential Tail Bounds -/

/-- The pushforward of `iidBernoulli p n` under `eBlocks` is `iidDist (iidBernoulli p m) N`. -/
lemma iidBernoulli_map_eBlocks (P : ARParams) :
    (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).map P.eBlocks =
      iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N := by
  refine probDist_ext fun eb => ?_
  unfold ProbDist.map iidDist PassiveOTProtocol.iidBernoulli
  dsimp only
  -- Split e : Fin P.n → Bool into coordinates j < N*m (determined by eb) and j ≥ N*m (free)
  have hterm : ∀ e : Fin P.n → Bool,
      (if P.eBlocks e = eb then ∏ j : Fin P.n, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) else 0) =
      ∏ j : Fin P.n,
        if hj : j.1 < P.N * P.m then
          if e j = eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                      ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
          then (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) else 0
        else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) := by
    intro e
    by_cases he : P.eBlocks e = eb
    · rw [if_pos he]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.1 < P.N * P.m
      · rw [dif_pos hj]
        have hval : e j = eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                             ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩ := by
          have := congrFun (congrFun he ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩)
            ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
          rw [← this]
          unfold eBlocks
          congr 1; apply Fin.ext
          dsimp only; rw [mul_comm, Nat.div_add_mod]
        rw [if_pos hval]
      · rw [dif_neg hj]
    · rw [if_neg he]; symm
      have hex : ∃ i u, P.eBlocks e i u ≠ eb i u := by
        by_contra hall; push_neg at hall; exact he (funext fun i => funext fun u => hall i u)
      obtain ⟨i, u, hne⟩ := hex
      have hlt_Nm : i.1 * P.m + u.1 < P.N * P.m := by
        have hi1 : i.1 + 1 ≤ P.N := i.2
        have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
        have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 h1
      let j : Fin P.n := ⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos hlt_Nm]
      have hdiv : (i.1 * P.m + u.1) / P.m = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt u.2, zero_add]
      have hmod : (i.1 * P.m + u.1) % P.m = u.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
      have hneq : e j ≠ eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_Nm)⟩
                           ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩ := by
        have hi_eq : (⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_Nm)⟩ : Fin P.N) = i :=
          Fin.ext hdiv
        have hu_eq : (⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩ : Fin P.m) = u := Fin.ext hmod
        rw [hi_eq, hu_eq]; exact hne
      rw [if_neg hneq]
  have hsum_eq : (∑ e : Fin P.n → Bool, if P.eBlocks e = eb then ∏ j : Fin P.n, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) else 0) =
      ∑ e : Fin P.n → Bool, ∏ j : Fin P.n,
        if hj : j.1 < P.N * P.m then
          if e j = eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                      ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
          then (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) else 0
        else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) :=
    Finset.sum_congr rfl fun e _ => hterm e
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (hsum_eq.trans ?_)
  · congr 1
  rw [← Fintype.prod_sum (fun (j : Fin P.n) (b : Bool) =>
    if hj : j.1 < P.N * P.m then
      if b = eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
      then (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf b else 0
    else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf b)]
  have hfac : ∀ j : Fin P.n,
      (∑ b : Bool,
        if hj : j.1 < P.N * P.m then
          if b = eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                    ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
          then (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf b else 0
        else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf b) =
      if hj : j.1 < P.N * P.m then
        (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf
          (eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
              ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩)
      else 1 := by
    intro j
    split_ifs with hj
    · simp [Fintype.sum_bool]
    · exact (ProbDist.bernoulli P.p P.hp0' P.hp1').sum_one
  simp_rw [hfac]
  -- Split Fin P.n product into j < N*m and j ≥ N*m, then reindex j < N*m as Fin P.N × Fin P.m
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin P.n => j.1 < P.N * P.m)]
  have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin P.n => ¬ j.1 < P.N * P.m),
      if hj : j.1 < P.N * P.m then
        (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf
          (eb ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
              ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩)
      else 1) = 1 :=
    Finset.prod_eq_one fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2]
  rw [hrest, mul_one, ← Fintype.prod_prod_type']
  refine Finset.prod_bij (fun j hj =>
      (⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (Finset.mem_filter.mp hj).2)⟩,
       ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := congrArg (fun p : Fin P.N × Fin P.m => p.1.1) heq
    have h2 := congrArg (fun p : Fin P.N × Fin P.m => p.2.1) heq
    dsimp only at h1 h2
    apply Fin.ext
    rw [← Nat.div_add_mod j₁.1 P.m, ← Nat.div_add_mod j₂.1 P.m, h1, h2]
  · intro ⟨i, u⟩ _
    have hlt_Nm : i.1 * P.m + u.1 < P.N * P.m := by
      have hi1 : i.1 + 1 ≤ P.N := i.2
      have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
      have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le h2 h1
    refine ⟨⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_Nm⟩, ?_⟩
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt u.2, zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
  · intro j hj
    rw [dif_pos (Finset.mem_filter.mp hj).2]

/-- **Correctness error bound**: `errProb ≤ Pr[¬ GoodDec]`. -/
theorem toProtocol_errProb_le (P : ARParams) :
    P.toProtocol.errProb P.p P.hp0' P.hp1' ≤
      (1 / 2 : ℝ) * ∑ b : Bool,
        ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0 := by
  unfold PassiveOTProtocol.errProb PassiveOTProtocol.fullDist
  rw [Fintype.sum_prod_type]
  have hhalf : ∀ b : Bool, (ProbDist.uniform (α := Bool)).pmf b = 1 / 2 := by
    intro b; simp [ProbDist.uniform]
  simp_rw [ProbDist.prod, hhalf]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hg : P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
  · have hok := P.real_Shat_eq_on_GoodDec w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2 hg
    simp only [hok, ne_eq, not_true_eq_false, ↓reduceIte, hg, mul_zero, le_rfl]
  · by_cases hne : P.toProtocol.Shatof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2 ≠ (if b then w.2.1 else w.1)
    · rw [if_pos hne, if_pos hg]
    · rw [if_neg hne, if_pos hg]
      exact mul_nonneg (by norm_num) ((P.toProtocol.worldDist P.p P.hp0' P.hp1').nonneg w)

set_option maxHeartbeats 800000 in
/-- **Bob's privacy bound**:
    If `ν_b = Pr_{world}[¬ GoodDec b]` and `ν = (ν_false + ν_true)/2`, then
    `bobLeakage ≤ binaryEntropy (min (2 * ν) (1 / 2))` (and `TV(P_{Pi|B=0}, P_{Pi|B=1}) ≤ ν_false + ν_true`). -/
theorem toProtocol_bob_tv_le (P : ARParams) :
    let ν := (1 / 2 : ℝ) * ∑ b : Bool,
        ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
    let Q := (P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
      (w.1, P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
    tvDistance Q (ProbDist.uniform.prod Q.snd) ≤ 2 * ν := by
  dsimp only
  set ν := (1 / 2 : ℝ) * ∑ b : Bool,
      ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
  -- Ideal view: replace Piof with idealPi (Xof doesn't depend on b!)
  let idealVA : Bool → PassiveOTProtocol.WorldSpace P.toProtocol → _ := fun b w =>
    (w.1, w.2.1, w.2.2.1, P.toProtocol.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2,
     P.idealPi w.1 w.2.1 w.2.2.1 (P.idealSig b w.2.2.2.1 w.2.2.2.2))
  let Q := (P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
    (w.1, P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
  let Qid := (P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
    (w.1, idealVA w.1 w.2)
  -- Step 1: Qid = U_Bool ⊗ Qid.snd (because idealSig has the EXACT same law for b = false and b = true!)
  have hQid_indep : ∀ b : Bool,
      ((P.toProtocol.worldDist P.p P.hp0' P.hp1').map (idealVA b)) =
      ((P.toProtocol.worldDist P.p P.hp0' P.hp1').map (idealVA false)) := by
    intro b
    -- Show idealVA b depends only on (w.1, w.2.1, w.2.2.1, idealSig b w.2.2.2.1 w.2.2.2.2),
    -- and idealSig b pushed forward from (Pb × iidBernoulli n) has law iidDist (treeSignalProb) N (indep of b)!
    let fVA : ((Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × P.toProtocol.RA) ×
        (Fin P.N → TreeSignal P.hd P.K P.root) → _ := fun p =>
      (p.1.1, p.1.2.1, p.1.2.2,
       (fun j : Fin P.n => if hj : j.1 < P.N * P.m then
          p.1.2.2.1 ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
                    ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
        else false),
       P.idealPi p.1.1 p.1.2.1 p.1.2.2 p.2)
    have hcomp : ∀ b' : Bool,
        (P.toProtocol.worldDist P.p P.hp0' P.hp1').map (idealVA b') =
        (((ProbDist.uniform.prod (ProbDist.uniform.prod P.toProtocol.Pa)).prod
          ((P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)).map
            fun rbe => P.idealSig b' rbe.1 rbe.2))).map fVA := by
      intro b'
      refine probDist_ext fun v => ?_
      unfold PassiveOTProtocol.worldDist ProbDist.map ProbDist.prod
      dsimp only
      -- Reassociate worldDist = ((U × U × Pa) × (Pb × iidBernoulli))
      have hlhs : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if idealVA b' w = v then
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf w.1 *
              ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf w.2.1 *
                (P.toProtocol.Pa.pmf w.2.2.1 *
                  (P.toProtocol.Pb.pmf w.2.2.2.1 *
                    (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf w.2.2.2.2)))
          else 0) =
          ∑ a : (Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × P.toProtocol.RA,
            ∑ sigs : Fin P.N → TreeSignal P.hd P.K P.root,
              if fVA (a, sigs) = v then
                ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf a.1 *
                  ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf a.2.1 * P.toProtocol.Pa.pmf a.2.2)) *
                (∑ rbe : P.toProtocol.RB × (Fin P.n → Bool),
                  if P.idealSig b' rbe.1 rbe.2 = sigs then
                    P.toProtocol.Pb.pmf rbe.1 * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf rbe.2
                  else 0)
              else 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s1 _ =>
          Finset.sum_congr rfl fun ra _ => ?_
        -- Group inner sum over (rb, e) by sigs = idealSig b' rb e
        have hgroup : ∀ rb e,
            (if idealVA b' (s0, s1, ra, rb, e) = v then
              (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
                ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 *
                  (P.toProtocol.Pa.pmf ra *
                    (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)))
            else 0) =
            ∑ sigs : Fin P.N → TreeSignal P.hd P.K P.root,
              if fVA ((s0, s1, ra), sigs) = v then
                if P.idealSig b' rb e = sigs then
                  ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
                    ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 * P.toProtocol.Pa.pmf ra)) *
                  (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
                else 0
              else 0 := by
          intro rb e
          rw [Finset.sum_eq_single (P.idealSig b' rb e)]
          · simp only [↓reduceIte]
            have hXeq : idealVA b' (s0, s1, ra, rb, e) = fVA ((s0, s1, ra), P.idealSig b' rb e) := by
              dsimp only [idealVA, fVA]
              congr 1; congr 1; congr 1; congr 1
              funext j; exact P.toProtocol_Xof s0 s1 b' ra rb e j
            rw [hXeq]; split_ifs <;> ring
          · intro sigs _ hne
            have hne' : P.idealSig b' rb e ≠ sigs := Ne.symm hne
            simp only [hne', ↓reduceIte, ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hgroup]
        have hswap1 : (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool, ∑ sigs : Fin P.N → TreeSignal P.hd P.K P.root,
            if fVA ((s0, s1, ra), sigs) = v then
              if P.idealSig b' rb e = sigs then
                ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
                  ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 * P.toProtocol.Pa.pmf ra)) *
                (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
              else 0
            else 0) =
            ∑ sigs : Fin P.N → TreeSignal P.hd P.K P.root, ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
              if fVA ((s0, s1, ra), sigs) = v then
                if P.idealSig b' rb e = sigs then
                  ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
                    ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 * P.toProtocol.Pa.pmf ra)) *
                  (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
                else 0
              else 0 := by
          trans (∑ rb : P.toProtocol.RB, ∑ sigs : Fin P.N → TreeSignal P.hd P.K P.root, ∑ e : Fin P.n → Bool,
            if fVA ((s0, s1, ra), sigs) = v then
              if P.idealSig b' rb e = sigs then
                ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
                  ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 * P.toProtocol.Pa.pmf ra)) *
                (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
              else 0
            else 0)
          · exact Finset.sum_congr rfl fun rb _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun sigs _ => ?_
        by_cases hv : fVA ((s0, s1, ra), sigs) = v
        · simp only [hv, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
      conv_rhs => rw [Fintype.sum_prod_type]
      dsimp only
      refine Eq.trans ?_ (Eq.trans hlhs ?_)
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : idealVA b' w = v <;> simp only [hw, ↓reduceIte]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun sigs _ => ?_
        by_cases hf : fVA (a, sigs) = v
        · simp only [hf, ↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun rbe _ => ?_
          by_cases hs : P.idealSig b' rbe.1 rbe.2 = sigs <;> simp only [hs, ↓reduceIte]
        · simp only [hf, ↓reduceIte]
    -- Now show the pushforward of (Pb × iidBernoulli n) under idealSig b' is independent of b'!
    have hsig_dist : ∀ b' : Bool,
        ((P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)).map
          fun rbe => P.idealSig b' rbe.1 rbe.2) =
        ((P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)).map
          fun rbe => P.idealSig false rbe.1 rbe.2) := by
      intro b'
      -- Both pushforwards equal the product distribution ∏ i, treeSignalProb P.hd (sigs i)!
      have hboth : ∀ b0 : Bool, ∀ sigs : Fin P.N → TreeSignal P.hd P.K P.root,
          (((P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)).map
            fun rbe => P.idealSig b0 rbe.1 rbe.2).pmf sigs) =
          ∏ i : Fin P.N, treeSignalProb P.hd (sigs i) := by
        intro b0 sigs
        -- Factor through eBlocks using iidBernoulli_map_eBlocks
        have hmap_eb :
            (((P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)).map
              fun rbe => P.idealSig b0 rbe.1 rbe.2).pmf sigs) =
            ∑ rb : P.toProtocol.RB, ∑ eb : Fin P.N → Fin P.m → Bool,
              if (fun i => idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i)) = sigs
              then P.toProtocol.Pb.pmf rb * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb
              else 0 := by
          unfold ProbDist.map ProbDist.prod
          dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun rb _ => ?_
          have hlaw := P.iidBernoulli_map_eBlocks
          have hpmf : ∀ eb, (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb =
              ∑ e : Fin P.n → Bool, if P.eBlocks e = eb then (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0 := by
            intro eb; rw [← hlaw]; unfold ProbDist.map; dsimp only
            refine Finset.sum_congr rfl fun e _ => by congr 1
          simp_rw [hpmf, Finset.mul_sum]
          have hgroup : ∀ e : Fin P.n → Bool,
              (if P.idealSig b0 rb e = sigs then P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0) =
              ∑ eb : Fin P.N → Fin P.m → Bool,
                if (fun i => idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i)) = sigs then
                  P.toProtocol.Pb.pmf rb * (if P.eBlocks e = eb then (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0)
                else 0 := by
            intro e
            rw [Finset.sum_eq_single (P.eBlocks e)]
            · simp only [↓reduceIte]; rfl
            · intro eb _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hgroup]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun eb _ => by split_ifs <;> simp
        rw [hmap_eb]
        -- Factor across i : Fin P.N using Fintype.prod_sum!
        have hprod_term : ∀ rb eb,
            (if (fun i => idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i)) = sigs
             then P.toProtocol.Pb.pmf rb * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb
             else 0) =
            ∏ i : Fin P.N,
              if idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i) = sigs i
              then (rbTreeDist P.hd P.K P.root).pmf (rb i) * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf (eb i)
              else 0 := by
          intro rb eb
          by_cases heq : (fun i => idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i)) = sigs
          · rw [if_pos heq]
            dsimp only [toProtocol, iidDist]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [if_pos (congrFun heq i)]
          · rw [if_neg heq]; symm
            have hex : ∃ i, idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i) ≠ sigs i := by
              by_contra hall; push_neg at hall; exact heq (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        have hsum_term : (∑ rb : P.toProtocol.RB, ∑ eb : Fin P.N → Fin P.m → Bool,
            if (fun i => idealBlockExec P.hd P.K P.root b0 true (eb i) (rb i)) = sigs
            then P.toProtocol.Pb.pmf rb * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb
            else 0) =
            ∑ p : P.toProtocol.RB × (Fin P.N → Fin P.m → Bool),
              ∏ i : Fin P.N, if idealBlockExec P.hd P.K P.root b0 true (p.2 i) (p.1 i) = sigs i
                then (rbTreeDist P.hd P.K P.root).pmf (p.1 i) * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf (p.2 i)
                else 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun eb _ => hprod_term rb eb
        rw [hsum_term]
        -- Reindex (rb, eb) as fun i => (eb i, rb i)
        let ePair : (P.toProtocol.RB × (Fin P.N → Fin P.m → Bool)) ≃
            (Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root) :=
          { toFun := fun p i => (p.2 i, p.1 i)
            invFun := fun f => (fun i => (f i).2, fun i => (f i).1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp ePair.symm]
        have hreidx : (∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
            ∏ i : Fin P.N, if idealBlockExec P.hd P.K P.root b0 true ((ePair.symm x).2 i) ((ePair.symm x).1 i) = sigs i
              then (rbTreeDist P.hd P.K P.root).pmf ((ePair.symm x).1 i) * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf ((ePair.symm x).2 i)
              else 0) =
            ∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
              ∏ i : Fin P.N, if idealBlockExec P.hd P.K P.root b0 true (x i).1 (x i).2 = sigs i
                then (rbTreeDist P.hd P.K P.root).pmf (x i).2 * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf (x i).1
                else 0 := rfl
        rw [hreidx]
        rw [← Fintype.prod_sum (fun (i : Fin P.N) (er : (Fin P.m → Bool) × RBTree P.hd P.K P.root) =>
          if idealBlockExec P.hd P.K P.root b0 true er.1 er.2 = sigs i
          then (rbTreeDist P.hd P.K P.root).pmf er.2 * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf er.1
          else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hm := idealBlockExec_root_matching P.m P.K P.hp0' P.hp1' P.hd b0 (sigs i)
        dsimp only [root]
        rw [← hm]
        refine Finset.sum_congr rfl fun er _ => ?_
        dsimp only [ProbDist.prod]
        by_cases he : idealBlockExec P.hd P.K (rootNode P.m P.hp0' P.hp1' P.hd) b0 true er.1 er.2 = sigs i
        · simp only [he, ↓reduceIte]; ring
        · simp only [he, ↓reduceIte]
      exact probDist_ext fun sigs => by rw [hboth b' sigs, hboth false sigs]
    rw [hcomp b, hcomp false, hsig_dist b]
  have hQid_prod : Qid = ProbDist.uniform.prod Qid.snd := by
    refine probDist_ext fun ⟨b, va⟩ => ?_
    have hmar : ∀ b' : Bool, Qid.pmf (b', va) = (1 / 2 : ℝ) * ((P.toProtocol.worldDist P.p P.hp0' P.hp1').map (idealVA false)).pmf va := by
      intro b'
      rw [← hQid_indep b']
      dsimp only [Qid, PassiveOTProtocol.fullDist, ProbDist.map, ProbDist.prod]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b']
      · simp only [Prod.mk.injEq, true_and, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      · intro b'' _ hne; refine Finset.sum_eq_zero fun w _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [ProbDist.prod, ProbDist.snd]
    rw [hmar b]
    have hsnd : (∑ x : Bool, Qid.pmf (x, va)) =
        ((P.toProtocol.worldDist P.p P.hp0' P.hp1').map (idealVA false)).pmf va := by
      rw [Fintype.sum_bool, hmar false, hmar true]; ring
    rw [hsnd]; simp [ProbDist.uniform]
  -- Step 2: TV(Q, Qid) ≤ ν (coupling on GoodDec!)
  have htv_Q_Qid : tvDistance Q Qid ≤ ν := by
    unfold tvDistance
    -- For every (b, va), |Q(b, va) - Qid(b, va)| ≤ ∑_{w: ¬GoodDec} 1{real=va or ideal=va} * fullDist(b, w)
    have hpt : ∀ p : Bool × _,
        |Q.pmf p - Qid.pmf p| ≤
        ∑ x : PassiveOTProtocol.FullSpace P.toProtocol,
          if ¬ P.GoodDec x.1 x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2 then
            ((if (x.1, P.toProtocol.VAof x.2.1 x.2.2.1 x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) = p then (P.toProtocol.fullDist P.p P.hp0' P.hp1').pmf x else 0) +
             (if (x.1, idealVA x.1 x.2) = p then (P.toProtocol.fullDist P.p P.hp0' P.hp1').pmf x else 0))
          else 0 := by
      intro p
      dsimp only [Q, Qid, ProbDist.map]
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
      by_cases hg : P.GoodDec x.1 x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      · have hpi := P.real_Piof_eq_idealPi_on_GoodDec x.2.1 x.2.2.1 x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hg
        have hva : P.toProtocol.VAof x.2.1 x.2.2.1 x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = idealVA x.1 x.2 := by
          dsimp only [PassiveOTProtocol.VAof, idealVA]; rw [hpi]
        simp only [hg, not_true_eq_false, ↓reduceIte, hva]
        by_cases hp : (x.1, idealVA x.1 x.2) = p
        · simp only [hp, ↓reduceIte, sub_self, abs_zero, le_rfl]
        · simp only [hp, ↓reduceIte, sub_self, abs_zero, le_rfl]
      · rw [if_pos hg]
        have hnn := (P.toProtocol.fullDist P.p P.hp0' P.hp1').nonneg x
        split_ifs <;> simp [abs_of_nonneg hnn] <;> linarith
    calc (1 / 2 : ℝ) * ∑ p, |Q.pmf p - Qid.pmf p|
        ≤ (1 / 2 : ℝ) * ∑ p, ∑ x : PassiveOTProtocol.FullSpace P.toProtocol,
            if ¬ P.GoodDec x.1 x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2 then
              ((if (x.1, P.toProtocol.VAof x.2.1 x.2.2.1 x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) = p then (P.toProtocol.fullDist P.p P.hp0' P.hp1').pmf x else 0) +
               (if (x.1, idealVA x.1 x.2) = p then (P.toProtocol.fullDist P.p P.hp0' P.hp1').pmf x else 0))
            else 0 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ x : PassiveOTProtocol.FullSpace P.toProtocol,
            if ¬ P.GoodDec x.1 x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2 then
              2 * (P.toProtocol.fullDist P.p P.hp0' P.hp1').pmf x
            else 0 := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hg : P.GoodDec x.1 x.2.2.2.1.2.1 x.2.2.2.2.1 x.2.2.2.2.2
          · simp [hg]
          · simp only [hg, not_false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
              Finset.sum_ite_eq, Finset.mem_univ]; ring
      _ = ν := by
          dsimp only [ν, PassiveOTProtocol.fullDist]
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [ProbDist.prod, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat]
          split_ifs <;> ring
  -- Step 3: TV(Q, U × Q.snd) ≤ TV(Q, Qid) + TV(U × Qid.snd, U × Q.snd) ≤ 2 * ν!
  have htv_snd : tvDistance ((ProbDist.uniform (α := Bool)).prod Qid.snd) ((ProbDist.uniform (α := Bool)).prod Q.snd) ≤ tvDistance Qid Q := by
    -- Data processing for snd (and prod with U preserves TV!)
    unfold tvDistance
    have hprod_eq : ∑ p : Bool × _, |((ProbDist.uniform (α := Bool)).prod Qid.snd).pmf p - ((ProbDist.uniform (α := Bool)).prod Q.snd).pmf p| =
        ∑ va, |Qid.snd.pmf va - Q.snd.pmf va| := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ b va, |(ProbDist.uniform (α := Bool)).pmf b * Qid.snd.pmf va - (ProbDist.uniform (α := Bool)).pmf b * Q.snd.pmf va| =
          (1 / 2 : ℝ) * |Qid.snd.pmf va - Q.snd.pmf va| := by
        intro b va
        simp only [ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
        ring
      simp_rw [ProbDist.prod, hterm, ← Finset.mul_sum]; ring
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsum_va : ∀ va, |Qid.snd.pmf va - Q.snd.pmf va| ≤ ∑ b : Bool, |Qid.pmf (b, va) - Q.pmf (b, va)| := by
      intro va
      have hs1 : Qid.snd.pmf va = ∑ b : Bool, Qid.pmf (b, va) := rfl
      have hs2 : Q.snd.pmf va = ∑ b : Bool, Q.pmf (b, va) := rfl
      rw [hs1, hs2, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    calc ∑ va, |Qid.snd.pmf va - Q.snd.pmf va|
        ≤ ∑ va, ∑ b : Bool, |Qid.pmf (b, va) - Q.pmf (b, va)| := Finset.sum_le_sum fun va _ => hsum_va va
      _ = ∑ p : Bool × _, |Qid.pmf p - Q.pmf p| := by
          rw [Finset.sum_comm]; symm; exact Fintype.sum_prod_type _
  have htri : tvDistance Q ((ProbDist.uniform (α := Bool)).prod Q.snd) ≤
      tvDistance Q Qid + tvDistance Qid ((ProbDist.uniform (α := Bool)).prod Q.snd) := by
    unfold tvDistance
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => abs_sub_le _ _ _) (by norm_num)
  have hsymm : tvDistance Qid Q = tvDistance Q Qid := by
    unfold tvDistance; congr 1
    exact Finset.sum_congr rfl fun p _ => abs_sub_comm _ _
  calc tvDistance Q ((ProbDist.uniform (α := Bool)).prod Q.snd)
      ≤ tvDistance Q Qid + tvDistance Qid ((ProbDist.uniform (α := Bool)).prod Q.snd) := htri
    _ = tvDistance Q Qid + tvDistance ((ProbDist.uniform (α := Bool)).prod Qid.snd) ((ProbDist.uniform (α := Bool)).prod Q.snd) := by
        congr 1; exact congrArg (fun d => tvDistance d _) hQid_prod
    _ ≤ tvDistance Q Qid + tvDistance Qid Q := by linarith
    _ = 2 * tvDistance Q Qid := by rw [hsymm]; ring
    _ ≤ 2 * ν := by linarith

/-- **Bob's privacy leakage bound**: `bobLeakage ≤ binaryEntropy (min (2 * ν) (1 / 2))`. -/
theorem toProtocol_bobLeakage_le (P : ARParams) :
    let ν := (1 / 2 : ℝ) * ∑ b : Bool,
        ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
    P.toProtocol.bobLeakage P.p P.hp0' P.hp1' ≤ hTilde (2 * ν) := by
  dsimp only
  set ν := (1 / 2 : ℝ) * ∑ b : Bool,
      ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
  set Q := (P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
    (w.1, P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
  have hsymm : P.toProtocol.bobLeakage P.p P.hp0' P.hp1' = mutualInfo Q := by
    unfold PassiveOTProtocol.bobLeakage mutualInfo
    have hfst : ((P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
        (P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1)).fst = Q.snd := by
      refine probDist_ext fun va => ?_
      unfold ProbDist.fst ProbDist.snd ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => by simp [Prod.mk.injEq, and_comm]
    have hsnd : ((P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
        (P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1)).snd = Q.fst := by
      refine probDist_ext fun b => ?_
      unfold ProbDist.fst ProbDist.snd ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun va _ => Finset.sum_congr rfl fun w _ => by simp [Prod.mk.injEq, and_comm]
    have hjoint : shannonEntropy ((P.toProtocol.fullDist P.p P.hp0' P.hp1').map fun w =>
        (P.toProtocol.VAof w.2.1 w.2.2.1 w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2, w.1)) = shannonEntropy Q := by
      unfold shannonEntropy
      rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
      refine Finset.sum_congr rfl fun ⟨b, va⟩ _ => ?_
      congr 1; unfold ProbDist.map; dsimp only [Equiv.prodComm]
      refine Finset.sum_congr rfl fun w _ => by simp [Prod.mk.injEq, and_comm]
    rw [hfst, hsnd, hjoint]; ring
  rw [hsymm]
  have hcont := condEntropy_continuity_uniform Q (by simp : 2 ≤ Fintype.card Bool)
  dsimp only at hcont
  have hlog1 : log2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
    have hc : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hc]; norm_num [log2]
  rw [hlog1, mul_zero, zero_add] at hcont
  have htv := P.toProtocol_bob_tv_le
  have hε0 : 0 ≤ tvDistance Q (ProbDist.uniform.prod Q.snd) := tvDistance_nonneg _ _
  have hε1 : tvDistance Q (ProbDist.uniform.prod Q.snd) ≤ 1 := tvDistance_le_one _ _
  have h1 : mutualInfo Q ≤ binaryEntropy (tvDistance Q (ProbDist.uniform.prod Q.snd)) :=
    le_trans hcont.1 hcont.2
  have h2 : binaryEntropy (tvDistance Q (ProbDist.uniform.prod Q.snd)) ≤
      hTilde (tvDistance Q (ProbDist.uniform.prod Q.snd)) := binaryEntropy_le_hTilde hε0 hε1
  have h3 : hTilde (tvDistance Q (ProbDist.uniform.prod Q.snd)) ≤ hTilde (2 * ν) :=
    hTilde_mono hε0 (le_trans hε0 htv) htv
  linarith

/-! ### Part 3: Exponential Tail Bounds on `¬ GoodDrop`, `¬ GoodDec`, and `lowWt` -/

/-- Helper: marginalizing `worldDist` down to `(rb, eBlocks e)` yields
    `iidDist ((iidBernoulli p m).prod (rbTreeDist P.hd P.K P.root)) P.N`. -/
lemma world_prob_of_rbe (P : ARParams)
    (Q : (Fin P.N → RBTree P.hd P.K P.root) → (Fin P.N → Fin P.m → Bool) → Prop) :
    (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if Q w.2.2.2.1 (P.eBlocks w.2.2.2.2) then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
    ∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
      if Q (fun i => (x i).2) (fun i => (x i).1)
      then (iidDist ((PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).prod
              (rbTreeDist P.hd P.K P.root)) P.N).pmf x
      else 0 := by
  -- Step 1: Sum out s0, s1, ra (= 1 each)
  have h1 : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if Q w.2.2.2.1 (P.eBlocks w.2.2.2.2) then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
      ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
        if Q rb (P.eBlocks e)
        then P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e
        else 0 := by
    unfold PassiveOTProtocol.worldDist
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ProbDist.prod]
    have hinner : ∀ s0 s1 ra,
        (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
          if Q rb (P.eBlocks e) then
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
              ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 *
                (P.toProtocol.Pa.pmf ra *
                  (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)))
          else 0) =
        ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 * P.toProtocol.Pa.pmf ra)) *
        (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
          if Q rb (P.eBlocks e) then
            P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e
          else 0) := by
      intro s0 s1 ra
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rb _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, P.toProtocol.Pa.sum_one, mul_one]
    simp_rw [← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
  rw [h1]
  -- Step 2: Push forward e via iidBernoulli_map_eBlocks
  have h2 : (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
        if Q rb (P.eBlocks e)
        then P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e
        else 0) =
      ∑ rb : P.toProtocol.RB, ∑ eb : Fin P.N → Fin P.m → Bool,
        if Q rb eb
        then P.toProtocol.Pb.pmf rb * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb
        else 0 := by
    refine Finset.sum_congr rfl fun rb _ => ?_
    have hlaw := P.iidBernoulli_map_eBlocks
    have hpmf : ∀ eb, (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb =
        ∑ e : Fin P.n → Bool, if P.eBlocks e = eb then (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0 := by
      intro eb; rw [← hlaw]; unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun e _ => by congr 1
    simp_rw [hpmf, Finset.mul_sum]
    have hgroup : ∀ e : Fin P.n → Bool,
        (if Q rb (P.eBlocks e) then P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0) =
        ∑ eb : Fin P.N → Fin P.m → Bool,
          if Q rb eb then
            P.toProtocol.Pb.pmf rb * (if P.eBlocks e = eb then (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e else 0)
          else 0 := by
      intro e
      rw [Finset.sum_eq_single (P.eBlocks e)]
      · simp only [↓reduceIte]
      · intro eb _ hne
        have hne' : P.eBlocks e ≠ eb := Ne.symm hne
        simp only [hne', ↓reduceIte, mul_zero, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hgroup]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun eb _ => by split_ifs <;> simp
  rw [h2]
  have hprod : (∑ rb : P.toProtocol.RB, ∑ eb : Fin P.N → Fin P.m → Bool,
      if Q rb eb then P.toProtocol.Pb.pmf rb * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf eb else 0) =
      ∑ p : P.toProtocol.RB × (Fin P.N → Fin P.m → Bool),
        if Q p.1 p.2 then P.toProtocol.Pb.pmf p.1 * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf p.2 else 0 :=
    (Fintype.sum_prod_type (fun p : P.toProtocol.RB × (Fin P.N → Fin P.m → Bool) =>
      if Q p.1 p.2 then P.toProtocol.Pb.pmf p.1 * (iidDist (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m) P.N).pmf p.2 else 0)).symm
  rw [hprod]
  -- Step 3: Reindex (rb, eb) ≃ (Fin P.N → (Fin P.m → Bool) × RBTree)
  let ePair : (P.toProtocol.RB × (Fin P.N → Fin P.m → Bool)) ≃
      (Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root) :=
    { toFun := fun p i => (p.2 i, p.1 i)
      invFun := fun f => (fun i => (f i).2, fun i => (f i).1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp ePair.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [ePair, Equiv.coe_fn_symm_mk]
  by_cases hq : Q (fun i => (x i).2) (fun i => (x i).1)
  · rw [if_pos hq, if_pos hq]
    dsimp only [toProtocol, iidDist, ProbDist.prod]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  · rw [if_neg hq, if_neg hq]

/-- **Drop-count tail bound**: `Pr_{world}[¬ GoodDrop b] ≤ exp(-N * (min η 1)^2 / 4)`. -/
theorem prob_not_GoodDrop_le (P : ARParams) (b : Bool) :
    (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if ¬ P.GoodDrop b w.2.2.2.1 w.2.2.2.2
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
    Real.exp (-(P.N : ℝ) * (min P.η 1) ^ 2 / 4) := by
  let Pblk := (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).prod (rbTreeDist P.hd P.K P.root)
  let f : (Fin P.m → Bool) × RBTree P.hd P.K P.root → ℝ := fun er =>
    if treeSignalLabel (idealBlockExec P.hd P.K P.root b true er.1 er.2) = none then 1 else 0
  have hf_bds : ∀ er, 0 ≤ f er ∧ f er ≤ 1 := fun er => by dsimp only [f]; split_ifs <;> norm_num
  -- Expected drop indicator = treeDropProb ≤ (2 * d)^K
  have hμ_le : (∑ er, Pblk.pmf er * f er) ≤ (2 * (1 - (1 - P.p) ^ P.m)) ^ P.K := by
    have hμ_eq : (∑ er, Pblk.pmf er * f er) = treeDropProb P.hd P.K P.root := by
      rw [← treeSignalProb_drop_eq P.hd P.K P.root]
      have hgroup : ∀ er, Pblk.pmf er * f er =
          ∑ s : TreeSignal P.hd P.K P.root,
            if treeSignalLabel s = none then
              if idealBlockExec P.hd P.K P.root b true er.1 er.2 = s then Pblk.pmf er else 0
            else 0 := by
        intro er
        rw [Finset.sum_eq_single (idealBlockExec P.hd P.K P.root b true er.1 er.2)]
        · dsimp only [f]; simp only [↓reduceIte]; split_ifs <;> ring
        · intro s _ hne
          have hne' : idealBlockExec P.hd P.K P.root b true er.1 er.2 ≠ s := Ne.symm hne
          simp only [hne', ↓reduceIte, ite_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hgroup]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : treeSignalLabel s = none
      · simp only [hs, ↓reduceIte]
        exact idealBlockExec_root_matching P.m P.K P.hp0' P.hp1' P.hd b s
      · simp [hs]
    rw [hμ_eq]
    have hd0 : 0 ≤ 1 - (1 - P.p) ^ P.m := by
      have : (1 - P.p) ^ P.m ≤ 1 := pow_le_one₀ (by linarith [P.hp_half]) (by linarith [P.hp0])
      linarith
    exact treeDropProb_le hd0 P.hd P.K P.root
  -- Rewrite LHS via world_prob_of_rbe
  have hQ : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if ¬ P.GoodDrop b w.2.2.2.1 w.2.2.2.2
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
      ∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
        if P.Dmax < ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = none))).length
        then (iidDist Pblk P.N).pmf x else 0 := by
    have h := P.world_prob_of_rbe (fun rb eb =>
      P.Dmax < ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (eb i) (rb i)) = none))).length)
    convert h using 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      unfold GoodDrop idealSig
      by_cases hlt : P.Dmax < ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (P.eBlocks w.2.2.2.2 i) (w.2.2.2.1 i)) = none))).length
      · rw [if_pos (not_le.mpr hlt), if_pos hlt]
      · rw [if_neg (not_not.mpr (not_lt.mp hlt)), if_neg hlt]
    · refine Finset.sum_congr rfl fun x _ => by congr 1
  rw [hQ]
  have htail := iid_sum_tail_le Pblk f (by norm_num : (0 : ℝ) < 1) hf_bds P.N P.hη0
  dsimp only at htail
  have h4 : (4 : ℝ) * 1 ^ 2 = 4 := by norm_num
  rw [h4] at htail
  refine le_trans ?_ htail
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hgt : P.Dmax < ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = none))).length
  · rw [if_pos hgt]
    have hsum_eq : (((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = none))).length : ℝ) =
        ∑ i : Fin P.N, f (x i) := by
      have hcard : ((List.finRange P.N).filter (fun i => decide (treeSignalLabel (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = none))).length =
          (Finset.univ.filter (fun i : Fin P.N => treeSignalLabel (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = none)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange P.N).filter _)]
        congr 1; ext i; simp [List.mem_filter, List.mem_finRange]
      rw [hcard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> simp
    have hDmax_ge : (P.N : ℝ) * ((2 * (1 - (1 - P.p) ^ P.m)) ^ P.K + P.η) ≤ (P.Dmax : ℝ) :=
      Nat.le_ceil _
    have hlt_real : (P.N : ℝ) * ((∑ er, Pblk.pmf er * f er) + P.η) < ∑ i : Fin P.N, f (x i) := by
      have h1 : (P.Dmax : ℝ) < ∑ i : Fin P.N, f (x i) := by rw [← hsum_eq]; exact Nat.cast_lt.mpr hgt
      have h2 : (P.N : ℝ) * ((∑ er, Pblk.pmf er * f er) + P.η) ≤ (P.N : ℝ) * ((2 * (1 - (1 - P.p) ^ P.m)) ^ P.K + P.η) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg P.N)
      linarith
    rw [if_pos hlt_real]
  · rw [if_neg hgt]
    split_ifs
    · exact (iidDist Pblk P.N).nonneg x
    · exact le_rfl

/-- Per-check exponential decay rate `checkDecayRate c η`: `1` if `checkQ c = 0`, else
    `(min (η / 2) (log2 (1 / checkQ c)))^2 / (4 * (log2 (1 / checkQ c))^2) > 0`. -/
noncomputable def checkDecayRate {m K : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {v : IdealTreeNode m d}
    (c : TreeCheckIdx hd K v) (η : ℝ) : ℝ :=
  if 0 < checkQ c then
    (min (η / 2) (log2 (1 / checkQ c))) ^ 2 / (4 * (log2 (1 / checkQ c)) ^ 2)
  else 1

lemma checkDecayRate_pos {m K : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {v : IdealTreeNode m d}
    (c : TreeCheckIdx hd K v) {η : ℝ} (hη : 0 < η) :
    0 < checkDecayRate c η := by
  unfold checkDecayRate
  split_ifs with hq
  · have hq4 : checkQ c ≤ 1 / 4 := (checkQ_bounds c).2
    have hB : 0 < log2 (1 / checkQ c) := by
      unfold log2
      refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
      rw [one_lt_div hq]; linarith
    have hmin : 0 < min (η / 2) (log2 (1 / checkQ c)) := lt_min (by linarith) hB
    positivity
  · exact zero_lt_one

/-- **Good-decoding tail bound**:
    `Pr_{world}[¬ GoodDec b] ≤ ∑ t : Fin P.M, (exp(-N * checkDecayRate c_t η) + 2^(-N * η / 2))`. -/
theorem prob_not_GoodDec_le (P : ARParams) (b : Bool) :
    (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
    ∑ t : Fin P.M,
      (Real.exp (-(P.N : ℝ) * checkDecayRate (P.checks.get t) P.η) +
       (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2)) := by
  -- Union bound over t : Fin P.M, splitting into atypicality + hash collision
  have hunion :
      (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
      ∑ t : Fin P.M,
        ((∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
            if b = checkTester (P.checks.get t) ∧
               P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t) ∉
                 swTypicalSet (checkQ (P.checks.get t)) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t))
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) +
         (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
            if b = checkTester (P.checks.get t) ∧
               ∃ v ∈ swTypicalSet (checkQ (P.checks.get t)) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t)),
                 v ≠ P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t) ∧
                 linHash (w.2.2.1.2.1 t) v = linHash (w.2.2.1.2.1 t) (P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t))
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    have hnn := (P.toProtocol.worldDist P.p P.hp0' P.hp1').nonneg w
    by_cases hg : P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
    · rw [if_neg (not_not.mpr hg)]
      exact Finset.sum_nonneg fun t _ => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    · rw [if_pos hg]
      unfold GoodDec at hg; dsimp only at hg; push_neg at hg
      obtain ⟨t₀, htest₀, hbad₀⟩ := hg
      have hsingle := Finset.single_le_sum (f := fun t : Fin P.M =>
          (if b = checkTester (P.checks.get t) ∧
              P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t) ∉
                swTypicalSet (checkQ (P.checks.get t)) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t))
           then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) +
          (if b = checkTester (P.checks.get t) ∧
              ∃ v ∈ swTypicalSet (checkQ (P.checks.get t)) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t)),
                v ≠ P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t) ∧
                linHash (w.2.2.1.2.1 t) v = linHash (w.2.2.1.2.1 t) (P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t))
           then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0))
        (fun t _ => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)) (Finset.mem_univ t₀)
      refine le_trans ?_ hsingle
      by_cases hmem : P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀) ∈
          swTypicalSet (checkQ (P.checks.get t₀)) (P.threshOf t₀) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀))
      · obtain ⟨v, hv_mem, hv_ne, hv_eq⟩ := hbad₀ hmem
        have hterm2 : (if b = checkTester (P.checks.get t₀) ∧
            ∃ v ∈ swTypicalSet (checkQ (P.checks.get t₀)) (P.threshOf t₀) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀)),
              v ≠ P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀) ∧
              linHash (w.2.2.1.2.1 t₀) v = linHash (w.2.2.1.2.1 t₀) (P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀))
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
            (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w := if_pos ⟨htest₀, v, hv_mem, hv_ne, hv_eq⟩
        rw [hterm2]
        have : 0 ≤ if b = checkTester (P.checks.get t₀) ∧
            P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀) ∉
              swTypicalSet (checkQ (P.checks.get t₀)) (P.threshOf t₀) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀))
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0 := by split_ifs <;> linarith
        linarith
      · rw [if_pos ⟨htest₀, hmem⟩]
        have : 0 ≤ if b = checkTester (P.checks.get t₀) ∧
            ∃ v ∈ swTypicalSet (checkQ (P.checks.get t₀)) (P.threshOf t₀) (P.idealActive b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀)),
              v ≠ P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀) ∧
              linHash (w.2.2.1.2.1 t₀) v = linHash (w.2.2.1.2.1 t₀) (P.idealErrVec b w.2.2.2.1 w.2.2.2.2 (P.checks.get t₀))
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0 := by split_ifs <;> linarith
        linarith
  refine le_trans hunion (Finset.sum_le_sum fun t _ => add_le_add ?_ ?_)
  · -- Bound atypicality term for check t
    set c := P.checks.get t
    by_cases htest : b = checkTester c
    · let Pblk := (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).prod (rbTreeDist P.hd P.K P.root)
      -- Rewrite via world_prob_of_rbe
      have hQ : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if b = checkTester c ∧
             P.idealErrVec b w.2.2.2.1 w.2.2.2.2 c ∉
               swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 c)
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
          ∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
            if (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                  then dotF2 (checkVec c) (x i).1 else false) ∉
               swTypicalSet (checkQ c) (P.threshOf t)
                 (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2))
            then (iidDist Pblk P.N).pmf x else 0 := by
        have h := P.world_prob_of_rbe (fun rb eb =>
          (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (eb i) (rb i)) = true
                then dotF2 (checkVec c) (eb i) else false) ∉
             swTypicalSet (checkQ c) (P.threshOf t)
               (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (eb i) (rb i))))
        convert h using 1
        · refine Finset.sum_congr rfl fun w _ => ?_
          have hact : P.idealActive b w.2.2.2.1 w.2.2.2.2 c =
              fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (P.eBlocks w.2.2.2.2 i) (w.2.2.2.1 i)) := by
            funext i; unfold idealActive idealSig; exact reachesFromStops_stopsOfSignal _ _
          have herr : P.idealErrVec b w.2.2.2.1 w.2.2.2.2 c =
              fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (P.eBlocks w.2.2.2.2 i) (w.2.2.2.1 i)) = true
                then dotF2 (checkVec c) (P.eBlocks w.2.2.2.2 i) else false := by
            funext i; unfold idealErrVec; rw [hact]
          rw [herr, hact]; simp [htest]
        · refine Finset.sum_congr rfl fun x _ => by congr 1
      rw [hQ]
      have hq_bds := checkQ_bounds c
      by_cases hq : 0 < checkQ c
      · -- Positive checkQ c: apply iid_sum_tail_le with B = log2 (1 / checkQ c)
        set q := checkQ c
        set B := log2 (1 / q)
        have hq4 : q ≤ 1 / 4 := hq_bds.2
        have h1mq : 0 < 1 - q := by linarith
        have hB_pos : 0 < B := by
          dsimp only [B]; unfold log2
          refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
          rw [one_lt_div hq]; linarith
        let f : (Fin P.m → Bool) × RBTree P.hd P.K P.root → ℝ := fun er =>
          if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true then
            if dotF2 (checkVec c) er.1 = true then log2 (1 / q) else log2 (1 / (1 - q))
          else 0
        have hf_bds : ∀ er, 0 ≤ f er ∧ f er ≤ B := by
          intro er; dsimp only [f, B]
          have hlog1mq_nn : 0 ≤ log2 (1 / (1 - q)) := by
            unfold log2; refine div_nonneg (Real.log_nonneg ?_) (le_of_lt (Real.log_pos (by norm_num)))
            rw [one_le_div h1mq]; linarith
          have hlog1mq_le : log2 (1 / (1 - q)) ≤ log2 (1 / q) := by
            unfold log2; refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos (by norm_num)))
            refine Real.log_le_log (div_pos one_pos h1mq) ?_
            exact one_div_le_one_div_of_le hq (by linarith)
          split_ifs <;> constructor <;> linarith
        -- Mean of f = checkW c * binaryEntropy q
        have hμ_eq : (∑ er, Pblk.pmf er * f er) = checkW c * binaryEntropy q := by
          have hlawT : (∑ er : (Fin P.m → Bool) × RBTree P.hd P.K P.root,
              if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = true
              then Pblk.pmf er else 0) = checkW c * checkQ c := by
            have h := idealBlockExec_root_check_law P.m P.K P.hp0' P.hp1' P.hd c true
            have htest' : checkTester (v := rootNode P.m P.hp0' P.hp1' P.hd) c = b := htest.symm
            rw [htest'] at h; dsimp only [Pblk, root]
            convert h using 1
            · refine Finset.sum_congr rfl fun er _ => by congr 1
            · simp
          have hlawF : (∑ er : (Fin P.m → Bool) × RBTree P.hd P.K P.root,
              if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = false
              then Pblk.pmf er else 0) = checkW c * (1 - checkQ c) := by
            have h := idealBlockExec_root_check_law P.m P.K P.hp0' P.hp1' P.hd c false
            have htest' : checkTester (v := rootNode P.m P.hp0' P.hp1' P.hd) c = b := htest.symm
            rw [htest'] at h; dsimp only [Pblk, root]
            convert h using 1
            · refine Finset.sum_congr rfl fun er _ => by congr 1
            · simp
          have hsplit : (∑ er, Pblk.pmf er * f er) =
              (∑ er, if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = true then Pblk.pmf er else 0) * log2 (1 / q) +
              (∑ er, if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = false then Pblk.pmf er else 0) * log2 (1 / (1 - q)) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun er _ => ?_
            dsimp only [f]
            by_cases hr : signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true
            · cases hd2 : dotF2 (checkVec c) er.1 <;> simp [hr, hd2]
            · simp [hr]
          rw [hsplit, hlawT, hlawF]
          unfold binaryEntropy negPLogP log2
          rw [if_neg (not_le.mpr hq), if_neg (not_le.mpr h1mq), one_div, one_div, Real.log_inv, Real.log_inv]
          ring
        have htail := iid_sum_tail_le Pblk f hB_pos hf_bds P.N (by linarith [P.hη0] : 0 < P.η / 2)
        dsimp only at htail
        rw [hμ_eq] at htail
        have hrate : checkDecayRate c P.η = (min (P.η / 2) B) ^ 2 / (4 * B ^ 2) := by
          unfold checkDecayRate; rw [if_pos hq]
        have hexp_eq : -(P.N : ℝ) * (min (P.η / 2) B) ^ 2 / (4 * B ^ 2) =
            -(P.N : ℝ) * checkDecayRate c P.η := by rw [hrate]; ring
        rw [hexp_eq] at htail
        refine le_trans ?_ htail
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hnot : (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
              then dotF2 (checkVec c) (x i).1 else false) ∉
            swTypicalSet q (P.threshOf t)
              (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2))
        · rw [if_pos hnot]
          have hgt : P.threshOf t < ∑ i : Fin P.N, f (x i) := by
            by_contra hle; push_neg at hle
            apply hnot
            rw [swTypicalSet, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i hi => by simp [hi], fun hq0 => absurd hq0 (ne_of_gt hq), ?_⟩
            have hll : swNegLogLike q (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2))
                (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                  then dotF2 (checkVec c) (x i).1 else false) = ∑ i : Fin P.N, f (x i) := by
              unfold swNegLogLike; refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [f]
              by_cases hr : signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
              · simp [hr, hq, show q < 1 by linarith]
              · simp [hr]
            rw [hll]; exact hle
          have hth : P.threshOf t = (P.N : ℝ) * (checkW c * binaryEntropy q + P.η / 2) := rfl
          rw [hth] at hgt
          rw [if_pos hgt]
        · rw [if_neg hnot]
          split_ifs
          · exact (iidDist Pblk P.N).nonneg x
          · exact le_rfl
      · -- checkQ c = 0: probability of atypicality is literally 0!
        have hq0 : checkQ c = 0 := le_antisymm (not_lt.mp hq) hq_bds.1
        have hzero_sum : (∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
            if (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                  then dotF2 (checkVec c) (x i).1 else false) ∉
               swTypicalSet (checkQ c) (P.threshOf t)
                 (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2))
            then (iidDist Pblk P.N).pmf x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hnot : (fun i => if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                then dotF2 (checkVec c) (x i).1 else false) ∉
              swTypicalSet (checkQ c) (P.threshOf t)
                (fun i => signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2))
          · rw [if_pos hnot]
            -- Some coordinate i has active = true and dotF2 = true, which has Pblk.pmf = 0!
            have hex : ∃ i : Fin P.N, signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true ∧
                dotF2 (checkVec c) (x i).1 = true := by
              by_contra hall; push_neg at hall
              apply hnot; rw [swTypicalSet, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun i hi => by simp [hi], fun _ i => ?_, ?_⟩
              · dsimp only
                by_cases hr : signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                · rw [if_pos hr]; cases hd2 : dotF2 (checkVec c) (x i).1
                  · rfl
                  · exact absurd hd2 (hall i hr)
                · simp [hr]
              · unfold swNegLogLike; rw [hq0]
                have hsum0 : (∑ i : Fin P.N,
                    if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true then
                      if (if signalReaches c (idealBlockExec P.hd P.K P.root b true (x i).1 (x i).2) = true
                          then dotF2 (checkVec c) (x i).1 else false) = true
                      then (if (0 : ℝ) < 0 then log2 (1 / 0) else 0)
                      else (if (0 : ℝ) < 1 then log2 (1 / (1 - 0)) else 0)
                    else 0) = 0 := by
                  refine Finset.sum_eq_zero fun i _ => ?_
                  split_ifs <;> simp [log2]
                rw [hsum0]
                unfold threshOf; rw [hq0, binaryEntropy_zero, mul_zero, zero_add]
                exact mul_nonneg (Nat.cast_nonneg P.N) (by linarith [P.hη0])
            obtain ⟨i, hr, hd2⟩ := hex
            have hlawT : (∑ er : (Fin P.m → Bool) × RBTree P.hd P.K P.root,
                if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = true
                then Pblk.pmf er else 0) = 0 := by
              have h := idealBlockExec_root_check_law P.m P.K P.hp0' P.hp1' P.hd c true
              have htest' : checkTester (v := rootNode P.m P.hp0' P.hp1' P.hd) c = b := htest.symm
              rw [htest'] at h
              have hq0' : checkQ (v := rootNode P.m P.hp0' P.hp1' P.hd) c = 0 := hq0
              simp only [↓reduceIte, hq0', mul_zero] at h
              dsimp only [Pblk, root]
              refine Eq.trans ?_ h
              exact Finset.sum_congr rfl fun er _ => if_congr Iff.rfl rfl rfl
            have hpmf0 : Pblk.pmf (x i) = 0 := by
              have hle := Finset.single_le_sum (f := fun er : (Fin P.m → Bool) × RBTree P.hd P.K P.root =>
                  if signalReaches c (idealBlockExec P.hd P.K P.root b true er.1 er.2) = true ∧ dotF2 (checkVec c) er.1 = true
                  then Pblk.pmf er else 0)
                (fun er _ => by split_ifs; exact Pblk.nonneg er; exact le_rfl) (Finset.mem_univ (x i))
              rw [if_pos ⟨hr, hd2⟩] at hle
              exact le_antisymm (by linarith) (Pblk.nonneg (x i))
            exact Finset.prod_eq_zero (Finset.mem_univ i) hpmf0
          · rw [if_neg hnot]
        rw [hzero_sum]; exact le_of_lt (Real.exp_pos _)
    · -- b ≠ checkTester c: LHS is 0!
      rw [Finset.sum_eq_zero fun w _ => by simp only [htest, false_and, ↓reduceIte]]
      exact le_of_lt (Real.exp_pos _)
  · -- Bound hash collision term for check t using linHash_two_universal + card_swTypicalSet_le!
    set c := P.checks.get t
    -- Factor worldDist: sum out s0, s1, X, K0, K1, Ms_{t' ≠ t}, leaving (rb, e) and Mt = Ms t!
    let MtType := Fin (P.rOf t) → Fin P.N → Bool
    have hcoll_factor :
        (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if b = checkTester c ∧
             ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b w.2.2.2.1 w.2.2.2.2 c),
               v ≠ P.idealErrVec b w.2.2.2.1 w.2.2.2.2 c ∧
               linHash (w.2.2.1.2.1 t) v = linHash (w.2.2.1.2.1 t) (P.idealErrVec b w.2.2.2.1 w.2.2.2.2 c)
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
        ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
          (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e) *
          (∑ Mt : MtType,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash Mt v = linHash Mt (P.idealErrVec b rb e c)
            then (ProbDist.uniform (α := MtType)).pmf Mt else 0) := by
      unfold PassiveOTProtocol.worldDist
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ProbDist.prod]
      -- Pull out s0, s1 first
      have hs01 : ∀ ra,
          (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
            else 0) =
          P.toProtocol.Pa.pmf ra *
          (∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e
            else 0) := by
        intro ra; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rb _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have hp01 : ∀ s0 s1,
          (∑ ra : P.toProtocol.RA, ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 *
              ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1 *
                (P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)))
            else 0) =
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s0 * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s1) *
          (∑ ra : P.toProtocol.RA, ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
            else 0) := by
        intro s0 s1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ra _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rb _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      simp_rw [hp01, ← Finset.sum_mul, ← Finset.mul_sum, ProbDist.uniform.sum_one, mul_one]
      rw [(ProbDist.uniform (α := Fin P.ℓ → Bool)).sum_one, one_mul]
      have hswap_ra : (∑ ra : P.toProtocol.RA, ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
          if b = checkTester c ∧
             ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
               v ≠ P.idealErrVec b rb e c ∧
               linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
          then P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
          else 0) =
          ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool, ∑ ra : P.toProtocol.RA,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
            else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun rb _ => Finset.sum_comm
      rw [hswap_ra]
      refine Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun e _ => ?_
      -- Marginal of uniform Pa on ra.2.1 t is uniform on MtType!
      have hmar : ∀ (Pcond : MtType → Prop) [DecidablePred Pcond],
          (∑ ra : P.toProtocol.RA, if Pcond (ra.2.1 t) then P.toProtocol.Pa.pmf ra else 0) =
          ∑ Mt : MtType, if Pcond Mt then (ProbDist.uniform (α := MtType)).pmf Mt else 0 := by
        intro Pcond _
        -- Both sides count fibers of the surjective linear projection ra ↦ ra.2.1 t
        -- Each fiber has equal cardinality |RA| / |MtType|!
        have hfiber : ∀ Mt : MtType,
            ((Finset.univ.filter (fun ra : P.toProtocol.RA => ra.2.1 t = Mt)).card : ℝ) *
              (Fintype.card MtType : ℝ) = (Fintype.card P.toProtocol.RA : ℝ) := by
          intro Mt
          have hcard : (Finset.univ.filter (fun ra : P.toProtocol.RA => ra.2.1 t = Mt)).card *
              Fintype.card MtType = Fintype.card P.toProtocol.RA := by
            dsimp only [toProtocol]
            let eSplit : ((Fin P.N → Fin P.m → Bool) × (∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool) ×
                  (Fin P.ℓ → Fin (P.N * P.m) → Bool) × (Fin P.ℓ → Fin (P.N * P.m) → Bool)) ≃
                { ra : (Fin P.N → Fin P.m → Bool) × (∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool) ×
                  (Fin P.ℓ → Fin (P.N * P.m) → Bool) × (Fin P.ℓ → Fin (P.N * P.m) → Bool) // ra.2.1 t = Mt } × MtType :=
              { toFun := fun ra =>
                  (⟨(ra.1, Function.update ra.2.1 t Mt, ra.2.2), Function.update_self t Mt ra.2.1⟩, ra.2.1 t)
                invFun := fun p => (p.1.1.1, Function.update p.1.1.2.1 t p.2, p.1.1.2.2)
                left_inv := fun ⟨X, Ms, K0, K1⟩ => by
                  refine Prod.ext rfl (Prod.ext ?_ rfl)
                  funext t'; by_cases ht' : t' = t
                  · subst ht'; simp [Function.update]
                  · simp [Function.update, ht']
                right_inv := fun ⟨⟨⟨X, Ms, K0, K1⟩, hra⟩, Mt'⟩ => by
                  apply Prod.ext
                  · apply Subtype.ext
                    refine Prod.ext rfl (Prod.ext ?_ rfl)
                    funext t'; by_cases ht' : t' = t
                    · subst ht'; dsimp only at hra; simp [Function.update, hra]
                    · simp [Function.update, ht']
                  · simp [Function.update] }
            have hce := Fintype.card_congr eSplit
            conv_rhs at hce => rw [Fintype.card_prod, Fintype.card_subtype]
            exact hce.symm
          exact_mod_cast hcard
        haveI : Nonempty P.toProtocol.RA := by dsimp only [toProtocol]; infer_instance
        have hpos_RA : (0 : ℝ) < (Fintype.card P.toProtocol.RA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hpos_Mt : (0 : ℝ) < (Fintype.card MtType : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hgroup : (∑ ra : P.toProtocol.RA, if Pcond (ra.2.1 t) then P.toProtocol.Pa.pmf ra else 0) =
            ∑ Mt : MtType, if Pcond Mt then
              ∑ ra : P.toProtocol.RA, if ra.2.1 t = Mt then P.toProtocol.Pa.pmf ra else 0
            else 0 := by
          have h1 : ∀ ra : P.toProtocol.RA,
              (if Pcond (ra.2.1 t) then P.toProtocol.Pa.pmf ra else 0) =
              ∑ Mt : MtType, if Pcond Mt then (if ra.2.1 t = Mt then P.toProtocol.Pa.pmf ra else 0) else 0 := by
            intro ra
            rw [Finset.sum_eq_single (ra.2.1 t)]
            · simp
            · intro Mt _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Mt _ => by split_ifs <;> simp
        rw [hgroup]
        refine Finset.sum_congr rfl fun Mt _ => ?_
        split_ifs
        · change (∑ ra : P.toProtocol.RA, if ra.2.1 t = Mt then (ProbDist.uniform (α := P.toProtocol.RA)).pmf ra else 0) =
              (ProbDist.uniform (α := MtType)).pmf Mt
          dsimp only [ProbDist.uniform]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hf := hfiber Mt
          field_simp [ne_of_gt hpos_RA, ne_of_gt hpos_Mt] at hf ⊢
          linarith
        · rfl
      have hpull : (∑ ra : P.toProtocol.RA,
          if b = checkTester c ∧
             ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
               v ≠ P.idealErrVec b rb e c ∧
               linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
          then P.toProtocol.Pa.pmf ra * (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e)
          else 0) =
          (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e) *
          (∑ ra : P.toProtocol.RA,
            if b = checkTester c ∧
               ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                 v ≠ P.idealErrVec b rb e c ∧
                 linHash (ra.2.1 t) v = linHash (ra.2.1 t) (P.idealErrVec b rb e c)
            then P.toProtocol.Pa.pmf ra else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ra _ => by split_ifs <;> ring
      rw [hpull]
      congr 1
      exact hmar (fun Mt => b = checkTester c ∧
        ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
          v ≠ P.idealErrVec b rb e c ∧ linHash Mt v = linHash Mt (P.idealErrVec b rb e c))
    rw [hcoll_factor]
    -- Bound inner Mt sum for every (rb, e) by 2^(-N * η / 2)
    have hinner_le : ∀ rb e,
        (∑ Mt : MtType,
          if b = checkTester c ∧
             ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
               v ≠ P.idealErrVec b rb e c ∧
               linHash Mt v = linHash Mt (P.idealErrVec b rb e c)
          then (ProbDist.uniform (α := MtType)).pmf Mt else 0) ≤
        (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) := by
      intro rb e
      set u := P.idealErrVec b rb e c
      set A := swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c)
      -- Union bound over v ∈ A
      have hub : (∑ Mt : MtType,
          if b = checkTester c ∧ ∃ v ∈ A, v ≠ u ∧ linHash Mt v = linHash Mt u
          then (ProbDist.uniform (α := MtType)).pmf Mt else 0) ≤
          ∑ v ∈ A, ∑ Mt : MtType,
            if v ≠ u ∧ linHash Mt v = linHash Mt u
            then (ProbDist.uniform (α := MtType)).pmf Mt else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun Mt _ => ?_
        have hnn := (ProbDist.uniform (α := MtType)).nonneg Mt
        by_cases hcond : b = checkTester c ∧ ∃ v ∈ A, v ≠ u ∧ linHash Mt v = linHash Mt u
        · rw [if_pos hcond]
          obtain ⟨_, v₀, hv₀A, hv₀ne, hv₀eq⟩ := hcond
          have hsingle := Finset.single_le_sum (s := A)
            (f := fun v => if v ≠ u ∧ linHash Mt v = linHash Mt u then (ProbDist.uniform (α := MtType)).pmf Mt else 0)
            (fun v _ => by split_ifs <;> linarith) hv₀A
          rwa [if_pos ⟨hv₀ne, hv₀eq⟩] at hsingle
        · rw [if_neg hcond]
          exact Finset.sum_nonneg fun v _ => by split_ifs <;> linarith
      -- Each v ∈ A contributes at most 2^(-rOf t) by linHash_two_universal!
      have hv_le : ∀ v ∈ A,
          (∑ Mt : MtType, if v ≠ u ∧ linHash Mt v = linHash Mt u
            then (ProbDist.uniform (α := MtType)).pmf Mt else 0) ≤
          ((2 : ℝ) ^ (P.rOf t))⁻¹ := by
        intro v _
        by_cases hne : v ≠ u
        · have hsimp : (∑ Mt : MtType, if v ≠ u ∧ linHash Mt v = linHash Mt u
              then (ProbDist.uniform (α := MtType)).pmf Mt else 0) =
              ∑ Mt : MtType, if linHash Mt v = linHash Mt u
              then (ProbDist.uniform (α := MtType)).pmf Mt else 0 :=
            Finset.sum_congr rfl fun Mt _ => if_congr (and_iff_right hne) rfl rfl
          rw [hsimp]
          have h2u := linHash_two_universal (ℓ := P.rOf t) hne
          rw [h2u]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_rfl]
        · rw [Finset.sum_eq_zero fun _ _ => if_neg (fun h => h.1 (not_not.mp hne))]
          positivity
      have hth_nn : 0 ≤ P.threshOf t := by
        unfold threshOf
        have hW := checkW_nonneg c
        have hh := binaryEntropy_nonneg _ (checkQ_bounds c).1 (by linarith [(checkQ_bounds c).2])
        exact mul_nonneg (Nat.cast_nonneg P.N) (add_nonneg (mul_nonneg hW hh) (by linarith [P.hη0]))
      have hcard := card_swTypicalSet_le (checkQ_bounds c).1 (by linarith [(checkQ_bounds c).2])
        hth_nn (P.idealActive b rb e c)
      have hr_ge : (P.N : ℝ) * (checkW c * binaryEntropy (checkQ c) + P.η) ≤ (P.rOf t : ℝ) :=
        Nat.le_ceil _
      have hexp_le : P.threshOf t - (P.rOf t : ℝ) ≤ -(P.N : ℝ) * P.η / 2 := by
        unfold threshOf; linarith
      calc (∑ Mt : MtType,
              if b = checkTester c ∧ ∃ v ∈ A, v ≠ u ∧ linHash Mt v = linHash Mt u
              then (ProbDist.uniform (α := MtType)).pmf Mt else 0)
          ≤ ∑ v ∈ A, ((2 : ℝ) ^ (P.rOf t))⁻¹ := le_trans hub (Finset.sum_le_sum hv_le)
        _ = (A.card : ℝ) * ((2 : ℝ) ^ (P.rOf t))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (P.threshOf t) * ((2 : ℝ) ^ (P.rOf t))⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 : ℝ) ^ (P.threshOf t - (P.rOf t : ℝ)) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, div_eq_mul_inv]
        _ ≤ (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    calc ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e) *
            (∑ Mt : MtType,
              if b = checkTester c ∧
                 ∃ v ∈ swTypicalSet (checkQ c) (P.threshOf t) (P.idealActive b rb e c),
                   v ≠ P.idealErrVec b rb e c ∧
                   linHash Mt v = linHash Mt (P.idealErrVec b rb e c)
              then (ProbDist.uniform (α := MtType)).pmf Mt else 0)
        ≤ ∑ rb : P.toProtocol.RB, ∑ e : Fin P.n → Bool,
            (P.toProtocol.Pb.pmf rb * (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf e) *
            (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) :=
          Finset.sum_le_sum fun rb _ => Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hinner_le rb e)
              (mul_nonneg (P.toProtocol.Pb.nonneg rb) ((PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).nonneg e))
      _ = (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum,
            (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).sum_one, mul_one,
            P.toProtocol.Pb.sum_one, one_mul]

/-- Total Hamming weight of the `N * m` used noise coordinates. -/
def usedWt (P : ARParams) (e : Fin P.n → Bool) : ℕ :=
  ∑ i : Fin P.N, ∑ u : Fin P.m, if P.eBlocks e i u = true then 1 else 0

/-- **Used-weight lower-tail bound**:
    `Pr_{world}[usedWt e < N * m * (p - η)] ≤ exp(-N * (min η 1)^2 / 4)`. -/
theorem prob_low_wt_le (P : ARParams) :
    (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if (P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
    Real.exp (-(P.N : ℝ) * (min P.η 1) ^ 2 / 4) := by
  let Pblk := (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).prod (rbTreeDist P.hd P.K P.root)
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr P.hm_pos
  let f : (Fin P.m → Bool) × RBTree P.hd P.K P.root → ℝ := fun er =>
    (PassiveOTProtocol.hammingWt er.1 : ℝ) / (P.m : ℝ)
  have hf_bds : ∀ er, 0 ≤ f er ∧ f er ≤ 1 := by
    intro er; dsimp only [f]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos), (div_le_one hm_pos).mpr ?_⟩
    have hle : PassiveOTProtocol.hammingWt er.1 ≤ P.m := by
      unfold PassiveOTProtocol.hammingWt
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast hle
  -- Mean of f = p
  have hμ_eq : (∑ er, Pblk.pmf er * f er) = P.p := by
    dsimp only [Pblk, ProbDist.prod, f]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ eb : Fin P.m → Bool,
        (∑ rb : RBTree P.hd P.K P.root,
          (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf eb * (rbTreeDist P.hd P.K P.root).pmf rb *
            ((PassiveOTProtocol.hammingWt eb : ℝ) / (P.m : ℝ))) =
        (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf eb *
          ((PassiveOTProtocol.hammingWt eb : ℝ) / (P.m : ℝ)) := by
      intro eb
      have hrw : ∀ rb, (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf eb * (rbTreeDist P.hd P.K P.root).pmf rb *
          ((PassiveOTProtocol.hammingWt eb : ℝ) / (P.m : ℝ)) =
          ((PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.m).pmf eb * ((PassiveOTProtocol.hammingWt eb : ℝ) / (P.m : ℝ))) *
            (rbTreeDist P.hd P.K P.root).pmf rb := fun rb => by ring
      simp_rw [hrw, ← Finset.mul_sum, (rbTreeDist P.hd P.K P.root).sum_one, mul_one]
    simp_rw [h1, ← mul_div_assoc, ← Finset.sum_div,
      PassiveOTProtocol.expected_hammingWt_iidBernoulli P.p P.hp0' P.hp1' P.m]
    field_simp [ne_of_gt hm_pos]
  -- Rewrite LHS via world_prob_of_rbe
  have hQ : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if (P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) =
      ∑ x : Fin P.N → (Fin P.m → Bool) × RBTree P.hd P.K P.root,
        if (∑ i : Fin P.N, f (x i)) < (P.N : ℝ) * (P.p - P.η)
        then (iidDist Pblk P.N).pmf x else 0 := by
    have h := P.world_prob_of_rbe (fun _ eb =>
      (∑ i : Fin P.N, (PassiveOTProtocol.hammingWt (eb i) : ℝ) / (P.m : ℝ)) < (P.N : ℝ) * (P.p - P.η))
    convert h using 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwt_eq : (P.usedWt w.2.2.2.2 : ℝ) =
        (P.m : ℝ) * ∑ i : Fin P.N, (PassiveOTProtocol.hammingWt (P.eBlocks w.2.2.2.2 i) : ℝ) / (P.m : ℝ) := by
      unfold usedWt PassiveOTProtocol.hammingWt
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      field_simp [ne_of_gt hm_pos]
    have hiff : ((P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) ↔
        ((∑ i : Fin P.N, (PassiveOTProtocol.hammingWt (P.eBlocks w.2.2.2.2 i) : ℝ) / (P.m : ℝ)) <
          (P.N : ℝ) * (P.p - P.η)) := by
      rw [hwt_eq]
      constructor <;> intro hlt <;> nlinarith
    simp [hiff]
  rw [hQ]
  have htail := iid_sum_lower_tail_le Pblk f (by norm_num : (0 : ℝ) < 1) hf_bds P.N P.hη0
  dsimp only at htail
  rw [hμ_eq] at htail
  have h4 : (4 : ℝ) * 1 ^ 2 = 4 := by norm_num
  rw [h4] at htail
  exact htail

end ARParams
end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
