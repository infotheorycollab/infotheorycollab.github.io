import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveSecrecy

/-!
# Alternating-Reserve Achievability: Alice's Privacy and Main Theorems

Completes the formal proof of:
- **Alice's privacy** (`toProtocol_alice_tv_le`, `toProtocol_aliceLeakage_le`) via injectivity on
  the good event `G_Alice`, Lemma 1 (`subdist_leftover_hash_lemma`), and Lemma 2
  (`condEntropy_continuity_uniform`).
- **Theorem 1 (`thm:achiev`)**: `alternating_reserve_achievability` and
  `alternating_reserve_posLabelCapacity_le`.
- **Corollary 1 (`cor:linear-deficit`)**: `cor_linear_deficit`.
- **Corollary 2 (`cor:lab-tight`)**: `cor_lab_tight`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

namespace ARParams

/-! ### Part 1: Pre-Final Independence, Deterministic View Reconstruction, and OTP Reduction -/

/-- Steps `0 .. N*m + 1 + 2*M` of `P.toProtocol.execPrefix` do NOT depend on `(s0, s1, K0, K1)`. -/
lemma toProtocol_preFinal_indep (P : ARParams)
    (s0 s1 s0' s1' : Fin P.ℓ → Bool) (b : Bool)
    (X : Fin P.N → Fin P.m → Bool)
    (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (K0 K1 K0' K1' : Fin P.ℓ → Fin (P.N * P.m) → Bool)
    (rb : P.toProtocol.RB) (e : Fin P.n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ P.N * P.m + 1 + 2 * P.M),
      P.toProtocol.execPrefix s0 s1 b (X, Ms, K0, K1) rb e k (le_trans hk (by dsimp only [toProtocol]; omega)) =
      P.toProtocol.execPrefix s0' s1' b (X, Ms, K0', K1') rb e k (le_trans hk (by dsimp only [toProtocol]; omega))
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := toProtocol_preFinal_indep P s0 s1 s0' s1' b X Ms K0 K1 K0' K1' rb e k (Nat.le_of_succ_le hk)
    simp only [PassiveOTProtocol.execPrefix]
    rw [ih]
    cases hsk : P.toProtocol.stepKind ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ with
    | bobMsg => rfl
    | channelUse idx =>
      have hchan : P.toProtocol.aliceChan ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ s0 s1 (X, Ms, K0, K1)
          (P.toProtocol.execPrefix s0' s1' b (X, Ms, K0', K1') rb e k (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2.2 =
          P.toProtocol.aliceChan ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ s0' s1' (X, Ms, K0', K1')
          (P.toProtocol.execPrefix s0' s1' b (X, Ms, K0', K1') rb e k (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2.2 := rfl
      rw [hchan]
    | aliceMsg =>
      have hlt : k < P.N * P.m + 1 + 2 * P.M := hk
      have hsend : P.toProtocol.aliceSend ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ s0 s1 (X, Ms, K0, K1)
          (P.toProtocol.execPrefix s0' s1' b (X, Ms, K0', K1') rb e k (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2.2 =
          P.toProtocol.aliceSend ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ s0' s1' (X, Ms, K0', K1')
          (P.toProtocol.execPrefix s0' s1' b (X, Ms, K0', K1') rb e k (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2.2 := by
        dsimp only [toProtocol]
        by_cases h1 : k = P.N * P.m
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1, dif_pos hlt, dif_pos hlt]
      rw [hsend]

/-- Alice's pre-final + abort/dropBits reply type. Has cardinality `2 ^ P.replyBits`. -/
abbrev ReplyT (P : ARParams) :=
  Bool × (Fin P.Dmax → Fin P.m → Bool) × (∀ t : Fin P.M, Fin (P.rOf t) → Bool)

lemma card_replyT (P : ARParams) : Fintype.card (ReplyT P) = 2 ^ P.replyBits := by
  unfold ReplyT replyBits
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
  congr 1; ring

/-- Bob's pre-privacy-amplification summary `u = (rb, yFull, Ms, reply)`. -/
abbrev ViewUT (P : ARParams) :=
  P.toProtocol.RB × (Fin P.n → Bool) × (∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool) × ReplyT P

/-- Base sample space `(X, Ms, rb, e)` independent of `(s0, s1, K0, K1)`. -/
abbrev BaseT (P : ARParams) :=
  (Fin P.N → Fin P.m → Bool) × (∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool) ×
  P.toProtocol.RB × (Fin P.n → Bool)

/-- Base distribution on `BaseT P`. -/
noncomputable def baseDist (P : ARParams) : ProbDist (BaseT P) :=
  ProbDist.uniform.prod (ProbDist.uniform.prod
    (P.toProtocol.Pb.prod (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n)))

/-- Pre-final transcript prefix (independent of `s0, s1, K0, K1`). -/
noncomputable def prePiOf (P : ARParams) (b : Bool) (x : BaseT P) :
    Fin (P.N * P.m + 1 + 2 * P.M) → P.toProtocol.MsgT :=
  (P.toProtocol.execPrefix (fun _ => false) (fun _ => false) b
    (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2
    (P.N * P.m + 1 + 2 * P.M) (by dsimp only [toProtocol]; omega)).2.2

/-- Full channel output `Y^n` as a function of `x : BaseT P`. -/
def yFullOf (P : ARParams) (x : BaseT P) : Fin P.n → Bool :=
  fun j =>
    if hj : j.1 < P.N * P.m then
      xor (x.1 ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (mul_comm P.N P.m))⟩
               ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩) (x.2.2.2 j)
    else x.2.2.2 j

lemma yFullOf_eq_Yof (P : ARParams) (s0 s1 : Fin P.ℓ → Bool) (b : Bool)
    (X : Fin P.N → Fin P.m → Bool) (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (K0 K1 : Fin P.ℓ → Fin (P.N * P.m) → Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool) :
    P.yFullOf (X, Ms, rb, e) = P.toProtocol.Yof s0 s1 b (X, Ms, K0, K1) rb e := by
  funext j
  unfold yFullOf PassiveOTProtocol.Yof
  rw [P.toProtocol_Xof s0 s1 b (X, Ms, K0, K1) rb e j]
  split_ifs <;> simp

/-- Block labels extracted from `prePiOf`. -/
noncomputable def labOf (P : ARParams) (b : Bool) (x : BaseT P) (i : Fin P.N) : Option Bool :=
  treeSignalLabel (signalFromStops (P.stopsFromPrefix (P.prePiOf b x) i))

/-- Alice's reply `(abort, dropBits, checkHashes)` extracted from `x : BaseT P`. -/
noncomputable def replyOf (P : ARParams) (b : Bool) (x : BaseT P) : ReplyT P :=
  let Ldrop : Fin P.N → Bool := fun i => decide (P.labOf b x i = none)
  let dropLen := ((List.finRange P.N).filter (fun i => Ldrop i)).length
  let abort := decide (P.Dmax < dropLen)
  let dropBits := if abort then (fun _ _ => false) else encodeDrop (D_max := P.Dmax) Ldrop x.1
  let hashes : ∀ t : Fin P.M, Fin (P.rOf t) → Bool := fun t => P.hashFromPrefix (P.prePiOf b x) t
  (abort, dropBits, hashes)

/-- Bob's pre-privacy-amplification summary `uOf b x : ViewUT P`. -/
noncomputable def uOf (P : ARParams) (b : Bool) (x : BaseT P) : ViewUT P :=
  (x.2.2.1, P.yFullOf x, x.2.1, P.replyOf b x)

/-- Masked unchosen blocks `Z_{1-b}` extracted from `x : BaseT P`. -/
noncomputable def zUnchosenOf (P : ARParams) (b : Bool) (x : BaseT P) : Fin (P.N * P.m) → Bool :=
  packMaskedBlocks P.hm_pos (fun i => decide (P.labOf b x i = some (!b))) x.1

/-- Masked chosen blocks `Z_b` extracted from `x : BaseT P`. -/
noncomputable def zChosenOf (P : ARParams) (b : Bool) (x : BaseT P) : Fin (P.N * P.m) → Bool :=
  packMaskedBlocks P.hm_pos (fun i => decide (P.labOf b x i = some b)) x.1

/-- Deterministically reconstruct the pre-final transcript from `(b, rb, yFull, Ms, hashes)`. -/
noncomputable def reconstructPrePi (P : ARParams) (b : Bool) (rb : P.toProtocol.RB)
    (yFull : Fin P.n → Bool)
    (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (hashes : ∀ t : Fin P.M, Fin (P.rOf t) → Bool) :
    (k : ℕ) → k ≤ P.N * P.m + 1 + 2 * P.M → (Fin k → P.toProtocol.MsgT)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := reconstructPrePi P b rb yFull Ms hashes k (Nat.le_of_succ_le hk)
    let m : P.toProtocol.MsgT :=
      if k < P.N * P.m then
        .empty
      else if k = P.N * P.m then
        .matrices Ms
      else if (k - (P.N * P.m + 1)) % 2 = 0 then
        let t_val := (k - (P.N * P.m + 1)) / 2
        if ht : t_val < P.M then .checkHash ⟨t_val, ht⟩ (hashes ⟨t_val, ht⟩) else .empty
      else
        let yPrev : Fin P.n → Option Bool := fun j => if j.1 < P.N * P.m then some (yFull j) else none
        P.toProtocol.bobSend ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ b rb yPrev prev
    fun i => if h : i.1 < k then prev ⟨i.1, h⟩ else m

lemma reconstructPrePi_eq (P : ARParams) (b : Bool) (x : BaseT P) :
    ∀ (k : ℕ) (hk : k ≤ P.N * P.m + 1 + 2 * P.M),
      P.reconstructPrePi b x.2.2.1 (P.yFullOf x) x.2.1 (P.replyOf b x).2.2 k hk =
        (P.toProtocol.execPrefix (fun _ => false) (fun _ => false) b
          (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2 k
          (le_trans hk (by dsimp only [toProtocol]; omega))).2.2
  | 0, _ => funext fun i => Fin.elim0 i
  | k + 1, hk => by
    have ih := reconstructPrePi_eq P b x k (Nat.le_of_succ_le hk)
    simp only [reconstructPrePi, PassiveOTProtocol.execPrefix]
    rw [ih]
    funext i
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      cases P.toProtocol.stepKind ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ <;>
        simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      by_cases h1 : k < P.N * P.m
      · simp only [h1, ↓reduceIte]
        have hsk : P.toProtocol.stepKind ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ =
            .channelUse ⟨k, lt_of_lt_of_le h1 P.Nm_le_n⟩ := by
          dsimp only [toProtocol]; rw [dif_pos h1]
        rw [hsk]; simp [hi, toProtocol]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k = P.N * P.m
        · subst h2
          simp only [↓reduceIte]
          have hsk : P.toProtocol.stepKind ⟨P.N * P.m, le_trans hk (by dsimp only [toProtocol]; omega)⟩ = .aliceMsg := by
            dsimp only [toProtocol]; rw [dif_neg (by omega), if_pos rfl]
          rw [hsk]; simp only [hi, ↓reduceDIte]
          dsimp only [toProtocol]; rw [if_pos rfl]
        · simp only [h2, ↓reduceIte]
          have hlt : k < P.N * P.m + 1 + 2 * P.M := hk
          by_cases hpar : (k - (P.N * P.m + 1)) % 2 = 0
          · simp only [hpar, ↓reduceIte]
            have hsk : P.toProtocol.stepKind ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ = .aliceMsg := by
              dsimp only [toProtocol]; rw [dif_neg h1, if_neg h2, if_pos hlt, if_pos hpar]
            rw [hsk]; simp only [hi, ↓reduceDIte]
            set t_val := (k - (P.N * P.m + 1)) / 2
            have ht : t_val < P.M := by dsimp only [t_val]; omega
            simp only [show (k - (P.N * P.m + 1)) / 2 = t_val by rfl, ht, ↓reduceDIte]
            -- Both equal .checkHash ⟨t_val, ht⟩ (hashFromPrefix (prePiOf b x) ⟨t_val, ht⟩)!
            have hidx_eq : P.N * P.m + 1 + 2 * t_val = k := by dsimp only [t_val]; omega
            have hmono := P.execPrefix_pi_mono (fun _ => false) (fun _ => false) b
              (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2
              (k + 1) (P.N * P.m + 1 + 2 * P.M) hk (by dsimp only [toProtocol]; omega) k (Nat.lt_succ_self k)
            dsimp only [replyOf, hashFromPrefix, prePiOf]
            rw [dif_pos (by omega : P.N * P.m + 1 + 2 * t_val < P.N * P.m + 1 + 2 * P.M)]
            have hfin : (⟨P.N * P.m + 1 + 2 * t_val, by omega⟩ : Fin (P.N * P.m + 1 + 2 * P.M)) =
                ⟨k, hlt⟩ := Fin.ext hidx_eq
            rw [hfin, hmono]; simp only [PassiveOTProtocol.execPrefix, hsk, lt_irrefl, ↓reduceDIte]
            dsimp only [toProtocol]
            rw [if_neg h2, dif_pos hlt]
            simp only [show (k - (P.N * P.m + 1)) / 2 = t_val by rfl, ht, ↓reduceDIte]
            rfl
          · simp only [hpar, ↓reduceIte]
            have hsk : P.toProtocol.stepKind ⟨k, le_trans hk (by dsimp only [toProtocol]; omega)⟩ = .bobMsg := by
              dsimp only [toProtocol]; rw [dif_neg h1, if_neg h2, if_pos hlt, if_neg hpar]
            rw [hsk]; simp only [hi, ↓reduceDIte]
            -- Show yPrev agrees with (fun j => if j.1 < N*m then some (yFullOf x j) else none)!
            have hy_eq : (fun j : Fin P.n => if j.1 < P.N * P.m then some (P.yFullOf x j) else none) =
                (P.toProtocol.execPrefix (fun _ => false) (fun _ => false) b
                  (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2 k
                  (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2.1 := by
              have hafter := (P.toProtocol_execPrefix_after_channel (fun _ => false) (fun _ => false) b
                (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2 k (by omega)
                (le_trans (Nat.le_of_succ_le hk) (by dsimp only [toProtocol]; omega))).2
              rw [hafter]
              funext j
              have hch := (P.toProtocol_execPrefix_channelUses (fun _ => false) (fun _ => false) b
                (x.1, x.2.1, fun _ _ => false, fun _ _ => false) x.2.2.1 x.2.2.2 (P.N * P.m) le_rfl).2 j
              rw [hch]
              unfold yFullOf
              by_cases hj : j.1 < P.N * P.m
              · rw [if_pos hj, dif_pos hj, dif_pos hj]
              · rw [if_neg hj, dif_neg hj]
            rw [hy_eq]

/-- Deterministically reconstruct Bob's full view `V_B` from `(u, K_{1-b}, C_{1-b}, K_b, C_b)`. -/
noncomputable def reconstructVB (P : ARParams) (b : Bool)
    (u : ViewUT P)
    (K_un : Fin P.ℓ → Fin (P.N * P.m) → Bool) (C_un : Fin P.ℓ → Bool)
    (K_ch : Fin P.ℓ → Fin (P.N * P.m) → Bool) (C_ch : Fin P.ℓ → Bool) :
    Bool × P.toProtocol.RB × (Fin P.n → Bool) × (Fin P.toProtocol.numSteps → P.toProtocol.MsgT) :=
  let prePi := P.reconstructPrePi b u.1 u.2.1 u.2.2.1 u.2.2.2.2.2 (P.N * P.m + 1 + 2 * P.M) le_rfl
  let K0 := if b then K_un else K_ch
  let K1 := if b then K_ch else K_un
  let C0 := if b then C_un else C_ch
  let C1 := if b then C_ch else C_un
  let piFull : Fin P.toProtocol.numSteps → P.toProtocol.MsgT := fun step =>
    if h : step.1 < P.N * P.m + 1 + 2 * P.M then prePi ⟨step.1, h⟩
    else .final u.2.2.2.1 u.2.2.2.2.1 K0 K1 C0 C1
  (b, u.1, u.2.1, piFull)

lemma reconstructVB_eq (P : ARParams) (s0 s1 : Fin P.ℓ → Bool) (b : Bool)
    (X : Fin P.N → Fin P.m → Bool) (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (K0 K1 : Fin P.ℓ → Fin (P.N * P.m) → Bool) (rb : P.toProtocol.RB) (e : Fin P.n → Bool) :
    let x : BaseT P := (X, Ms, rb, e)
    let K_un := if b then K0 else K1
    let K_ch := if b then K1 else K0
    let s_un := if b then s0 else s1
    let s_ch := if b then s1 else s0
    let C_un : Fin P.ℓ → Bool := fun r => xor (s_un r) (linHash K_un (P.zUnchosenOf b x) r)
    let C_ch : Fin P.ℓ → Bool := fun r => xor (s_ch r) (linHash K_ch (P.zChosenOf b x) r)
    P.reconstructVB b (P.uOf b x) K_un C_un K_ch C_ch =
      P.toProtocol.VBof s0 s1 b (X, Ms, K0, K1) rb e := by
  dsimp only
  unfold reconstructVB PassiveOTProtocol.VBof
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact P.yFullOf_eq_Yof s0 s1 b X Ms K0 K1 rb e
  · funext step
    dsimp only
    have hpre := P.reconstructPrePi_eq b (X, Ms, rb, e) (P.N * P.m + 1 + 2 * P.M) le_rfl
    have hindep := P.toProtocol_preFinal_indep s0 s1 (fun _ => false) (fun _ => false) b X Ms K0 K1
      (fun _ _ => false) (fun _ _ => false) rb e (P.N * P.m + 1 + 2 * P.M) le_rfl
    by_cases hlt : step.1 < P.N * P.m + 1 + 2 * P.M
    · simp only [hlt, ↓reduceDIte]
      dsimp only [uOf]
      rw [hpre, ← hindep]
      have hmono := P.execPrefix_pi_mono s0 s1 b (X, Ms, K0, K1) rb e
        (P.N * P.m + 1 + 2 * P.M) P.toProtocol.numSteps (by dsimp only [toProtocol]; omega) le_rfl step.1 hlt
      exact hmono.symm
    · simp only [hlt, ↓reduceDIte]
      have hstep_eq : step = ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ := by
        apply Fin.ext; dsimp only
        have hlt2 : step.1 < P.N * P.m + 1 + 2 * P.M + 1 := step.2
        omega
      rw [hstep_eq]
      have hfin := P.toProtocol_Piof_final s0 s1 b (X, Ms, K0, K1) rb e
      dsimp only at hfin
      rw [hfin]
      -- Show stopsFromPrefix Piof = stopsFromPrefix (prePiOf b (X, Ms, rb, e))
      have hstops : ∀ i, P.stopsFromPrefix (P.toProtocol.Piof s0 s1 b (X, Ms, K0, K1) rb e) i =
          P.stopsFromPrefix (P.prePiOf b (X, Ms, rb, e)) i := by
        intro i; funext c
        unfold stopsFromPrefix PassiveOTProtocol.Piof prePiOf
        have hidx : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < P.N * P.m + 1 + 2 * P.M := by
          have := (checkPos c).2; dsimp only [M, checks]; omega
        rw [dif_pos (by dsimp only [toProtocol]; omega), dif_pos hidx]
        have hmono := P.execPrefix_pi_mono s0 s1 b (X, Ms, K0, K1) rb e
          (P.N * P.m + 1 + 2 * P.M) P.toProtocol.numSteps (by dsimp only [toProtocol]; omega) le_rfl
          (P.N * P.m + 1 + 2 * (checkPos c).1 + 1) hidx
        rw [hmono, hindep]
      simp_rw [hstops]
      cases b <;> rfl

/-- Data processing for `tvDistance` against `U_S ⊗ P_V` under a deterministic map on `V`. -/
lemma tvDistance_uniform_map_snd_le {S V V' : Type*} [Fintype S] [Fintype V] [Fintype V'] [Nonempty S]
    (P : ProbDist (S × V)) (g : V → V') :
    let Q := P.map (fun p => (p.1, g p.2))
    tvDistance Q (ProbDist.uniform.prod Q.snd) ≤ tvDistance P (ProbDist.uniform.prod P.snd) := by
  dsimp only
  unfold tvDistance
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun s _ => ?_
  have hQpmf : ∀ v' : V',
      (P.map (fun p => (p.1, g p.2))).pmf (s, v') = ∑ v : V, if g v = v' then P.pmf (s, v) else 0 := by
    intro v'; unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun v _ => by simp [eq_comm]
    · intro s' _ hne; refine Finset.sum_eq_zero fun v _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQsnd : ∀ v' : V',
      (P.map (fun p => (p.1, g p.2))).snd.pmf v' = ∑ v : V, if g v = v' then P.snd.pmf v else 0 := by
    intro v'; unfold ProbDist.snd ProbDist.map; dsimp only
    have h1 : (∑ x : S, ∑ a : S × V, if (a.1, g a.2) = (x, v') then P.pmf a else 0) =
        ∑ a : S, ∑ b : V, if g b = v' then P.pmf (a, b) else 0 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [Prod.mk.injEq]
      · intro x _ hne; simp [Prod.mk.injEq, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ v : V, if g v = v' then ∑ a : S, P.pmf (a, v) else 0) =
        ∑ a : S, ∑ b : V, if g b = v' then P.pmf (a, b) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : g b = v' <;> simp [hb]
    refine Eq.trans ?_ (h1.trans h2.symm)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a.1, g a.2) = (x, v') <;> simp only [ha, ↓reduceIte]
  have hpt : ∀ v' : V',
      |(P.map (fun p => (p.1, g p.2))).pmf (s, v') -
        (ProbDist.uniform.prod (P.map (fun p => (p.1, g p.2))).snd).pmf (s, v')| ≤
      ∑ v : V, if g v = v' then |P.pmf (s, v) - (ProbDist.uniform.prod P.snd).pmf (s, v)| else 0 := by
    intro v'
    dsimp only [ProbDist.prod]
    rw [hQpmf v', hQsnd v', Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ v : V, ((if g v = v' then P.pmf (s, v) else 0) -
            (ProbDist.uniform (α := S)).pmf s * (if g v = v' then P.snd.pmf v else 0))|
        ≤ ∑ v : V, |(if g v = v' then P.pmf (s, v) else 0) -
            (ProbDist.uniform (α := S)).pmf s * (if g v = v' then P.snd.pmf v else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  calc ∑ v' : V', |(P.map (fun p => (p.1, g p.2))).pmf (s, v') -
          (ProbDist.uniform.prod (P.map (fun p => (p.1, g p.2))).snd).pmf (s, v')|
      ≤ ∑ v' : V', ∑ v : V, if g v = v' then |P.pmf (s, v) - (ProbDist.uniform.prod P.snd).pmf (s, v)| else 0 :=
        Finset.sum_le_sum fun v' _ => hpt v'
    _ = ∑ v : V, |P.pmf (s, v) - (ProbDist.uniform.prod P.snd).pmf (s, v)| := by
        rw [Finset.sum_comm]; simp

/-- **One-time-pad + data-processing reduction for Alice's privacy**:
    `TV(P_{S_{1-b}, V_B | B=b}, U_ℓ ⊗ P_{V_B | B=b}) ≤ TV(P_{H(K, Z_{1-b}), (u, K)}, U_ℓ ⊗ P_{u, K})`. -/
theorem tvDistance_worldUnchosenView_le (P : ARParams) (b : Bool) :
    let KeyT := Fin P.ℓ → Fin (P.N * P.m) → Bool
    let Phash : ProbDist ((Fin P.ℓ → Bool) × (ViewUT P × KeyT)) :=
      (P.baseDist.prod (ProbDist.uniform (α := KeyT))).map fun p =>
        (linHash p.2 (P.zUnchosenOf b p.1), (P.uOf b p.1, p.2))
    let Pun := P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b
    tvDistance Pun (ProbDist.uniform.prod Pun.snd) ≤
      tvDistance Phash (ProbDist.uniform.prod Phash.snd) := by
  dsimp only
  set KeyT := Fin P.ℓ → Fin (P.N * P.m) → Bool
  set Phash : ProbDist ((Fin P.ℓ → Bool) × (ViewUT P × KeyT)) :=
    (P.baseDist.prod (ProbDist.uniform (α := KeyT))).map fun p =>
      (linHash p.2 (P.zUnchosenOf b p.1), (P.uOf b p.1, p.2))
  set Pun := P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b
  -- Define Pcore on (S_un, (u, K_un, C_un, K_ch, C_ch))
  -- where (S_un, (x, K_un), K_ch, S_ch) are independent, C_un = S_un ⊕ H(K_un, Z_un), C_ch = S_ch ⊕ H(K_ch, Z_ch)
  let Pcore : ProbDist ((Fin P.ℓ → Bool) × (ViewUT P × KeyT × (Fin P.ℓ → Bool) × KeyT × (Fin P.ℓ → Bool))) :=
    ((ProbDist.uniform (α := Fin P.ℓ → Bool)).prod ((ProbDist.uniform (α := Fin P.ℓ → Bool)).prod (P.baseDist.prod
      ((ProbDist.uniform (α := KeyT)).prod (ProbDist.uniform (α := KeyT)))))).map fun q =>
        let s_un := q.1
        let s_ch := q.2.1
        let x := q.2.2.1
        let K_un := q.2.2.2.1
        let K_ch := q.2.2.2.2
        (s_un, (P.uOf b x, K_un, fun r => xor (s_un r) (linHash K_un (P.zUnchosenOf b x) r),
                K_ch, fun r => xor (s_ch r) (linHash K_ch (P.zChosenOf b x) r)))
  -- Step 1: Pun = Pcore.map (fun p => (p.1, reconstructVB b p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
  have hPun_eq : Pun = Pcore.map (fun p => (p.1, P.reconstructVB b p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) := by
    rw [probDist_map_comp]
    -- Establish bijection between WorldSpace and (S_un, S_ch, BaseT, K_un, K_ch) preserving product probabilities!
    let eW : PassiveOTProtocol.WorldSpace P.toProtocol ≃
        (Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × BaseT P × KeyT × KeyT :=
      { toFun := fun w =>
          (if b then w.1 else w.2.1, if b then w.2.1 else w.1,
           (w.2.2.1.1, w.2.2.1.2.1, w.2.2.2.1, w.2.2.2.2),
           if b then w.2.2.1.2.2.1 else w.2.2.1.2.2.2,
           if b then w.2.2.1.2.2.2 else w.2.2.1.2.2.1)
        invFun := fun q =>
          (if b then q.1 else q.2.1, if b then q.2.1 else q.1,
           (q.2.2.1.1, q.2.2.1.2.1, if b then q.2.2.2.1 else q.2.2.2.2, if b then q.2.2.2.2 else q.2.2.2.1),
           q.2.2.1.2.2.1, q.2.2.1.2.2.2)
        left_inv := fun ⟨s0, s1, ⟨X, Ms, K0, K1⟩, rb, e⟩ => by cases b <;> rfl
        right_inv := fun ⟨su, sc, ⟨X, Ms, rb, e⟩, Ku, Kc⟩ => by cases b <;> rfl }
    refine probDist_ext fun y => ?_
    unfold Pun PassiveOTProtocol.worldUnchosenView ProbDist.map
    dsimp only [Function.comp_apply]
    rw [← Equiv.sum_comp eW.symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases q with ⟨su, sc, ⟨X, Ms, rb, e⟩, Ku, Kc⟩
    have hVB : P.reconstructVB b (P.uOf b (X, Ms, rb, e)) Ku
        (fun r => xor (su r) (linHash Ku (P.zUnchosenOf b (X, Ms, rb, e)) r)) Kc
        (fun r => xor (sc r) (linHash Kc (P.zChosenOf b (X, Ms, rb, e)) r)) =
        P.toProtocol.VBof (if b then su else sc) (if b then sc else su) b
          (X, Ms, if b then Ku else Kc, if b then Kc else Ku) rb e := by
      have h := P.reconstructVB_eq (if b then su else sc) (if b then sc else su) b X Ms
        (if b then Ku else Kc) (if b then Kc else Ku) rb e
      cases b <;> exact h
    have hsu : (if b then (if b then su else sc) else (if b then sc else su)) = su := by
      cases b <;> rfl
    -- Probabilities match because uniform on product = product of uniforms!
    have hsymm : eW.symm (su, sc, (X, Ms, rb, e), Ku, Kc) =
        (if b then su else sc, if b then sc else su,
         (X, Ms, if b then Ku else Kc, if b then Kc else Ku), rb, e) := rfl
    have hprob : (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf (eW.symm (su, sc, (X, Ms, rb, e), Ku, Kc)) =
        ((ProbDist.uniform (α := Fin P.ℓ → Bool)).prod ((ProbDist.uniform (α := Fin P.ℓ → Bool)).prod (P.baseDist.prod
          ((ProbDist.uniform (α := KeyT)).prod (ProbDist.uniform (α := KeyT)))))).pmf
          (su, sc, (X, Ms, rb, e), Ku, Kc) := by
      rw [hsymm]
      unfold PassiveOTProtocol.worldDist baseDist toProtocol
      dsimp only [ProbDist.prod, ProbDist.uniform, KeyT]
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, one_div]
      ring
    rw [hprob, hsymm]
    by_cases hy : (su, P.reconstructVB b (P.uOf b (X, Ms, rb, e)) Ku
        (fun r => xor (su r) (linHash Ku (P.zUnchosenOf b (X, Ms, rb, e)) r))
        Kc (fun r => xor (sc r) (linHash Kc (P.zChosenOf b (X, Ms, rb, e)) r))) = y
    · simp only [hsu, hVB, hy, ↓reduceIte]
    · simp only [hsu, hVB, hy, ↓reduceIte]
  -- Step 2: TV(Pcore, U × Pcore.snd) = TV(Phash, U × Phash.snd)!
  have hPcore_tv : tvDistance Pcore (ProbDist.uniform.prod Pcore.snd) =
      tvDistance Phash (ProbDist.uniform.prod Phash.snd) := by
    -- Compute Pcore.pmf (s, (u, Ku, Cu, Kc, Cc)) = (2^(-ℓ))^2 * |KeyT|⁻¹ * Phash.pmf (s ⊕ Cu, (u, Ku))!
    have hPcore_pmf : ∀ (s : Fin P.ℓ → Bool) (u : ViewUT P) (Ku : KeyT) (Cu : Fin P.ℓ → Bool)
        (Kc : KeyT) (Cc : Fin P.ℓ → Bool),
        Pcore.pmf (s, (u, Ku, Cu, Kc, Cc)) =
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
        (ProbDist.uniform (α := KeyT)).pmf Kc *
        Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) := by
      intro s u Ku Cu Kc Cc
      dsimp only [Pcore, Phash, ProbDist.map, ProbDist.prod]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · simp only [Prod.mk.injEq, true_and]
        rw [Fintype.sum_prod_type]
        -- Swap sc inside so we can sum out sc uniquely!
        have hswap : (∑ sc : Fin P.ℓ → Bool, ∑ xK : BaseT P × KeyT × KeyT,
            if P.uOf b xK.1 = u ∧ xK.2.1 = Ku ∧
               (fun r => xor (s r) (linHash xK.2.1 (P.zUnchosenOf b xK.1) r)) = Cu ∧
               xK.2.2 = Kc ∧ (fun r => xor (sc r) (linHash xK.2.2 (P.zChosenOf b xK.1) r)) = Cc
            then (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
              ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf sc *
                (P.baseDist.pmf xK.1 * ((ProbDist.uniform (α := KeyT)).pmf xK.2.1 * (ProbDist.uniform (α := KeyT)).pmf xK.2.2)))
            else 0) =
          ∑ xK : BaseT P × KeyT × KeyT,
            if P.uOf b xK.1 = u ∧ xK.2.1 = Ku ∧
               (fun r => xor (s r) (linHash xK.2.1 (P.zUnchosenOf b xK.1) r)) = Cu ∧ xK.2.2 = Kc
            then (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
              ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
                (P.baseDist.pmf xK.1 * ((ProbDist.uniform (α := KeyT)).pmf xK.2.1 * (ProbDist.uniform (α := KeyT)).pmf xK.2.2)))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xK _ => ?_
          rw [Finset.sum_eq_single (fun r => xor (Cc r) (linHash xK.2.2 (P.zChosenOf b xK.1) r))]
          · have hsc_eq : (fun r => xor (xor (Cc r) (linHash xK.2.2 (P.zChosenOf b xK.1) r))
                (linHash xK.2.2 (P.zChosenOf b xK.1) r)) = Cc := by funext r; simp
            simp only [hsc_eq, and_true, ProbDist.uniform]
          · intro sc _ hne
            have hne' : (fun r => xor (sc r) (linHash xK.2.2 (P.zChosenOf b xK.1) r)) ≠ Cc := by
              intro heq; apply hne; funext r
              have := congrFun heq r; simp [← this]
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hswap, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hKc_sum : ∀ x Ku',
            (∑ Kc' : KeyT,
              if P.uOf b x = u ∧ Ku' = Ku ∧
                 (fun r => xor (s r) (linHash Ku' (P.zUnchosenOf b x) r)) = Cu ∧ Kc' = Kc
              then (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
                ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
                  (P.baseDist.pmf x * ((ProbDist.uniform (α := KeyT)).pmf Ku' * (ProbDist.uniform (α := KeyT)).pmf Kc')))
              else 0) =
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
              (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
              (ProbDist.uniform (α := KeyT)).pmf Kc *
              (if linHash Ku' (P.zUnchosenOf b x) = (fun r => xor (s r) (Cu r)) ∧ P.uOf b x = u ∧ Ku' = Ku
               then P.baseDist.pmf x * (ProbDist.uniform (α := KeyT)).pmf Ku' else 0) := by
          intro x Ku'
          rw [Finset.sum_eq_single Kc]
          · have hiff : ((fun r => xor (s r) (linHash Ku' (P.zUnchosenOf b x) r)) = Cu) ↔
                (linHash Ku' (P.zUnchosenOf b x) = (fun r => xor (s r) (Cu r))) := by
              constructor
              · intro h; funext r; have := congrFun h r; simp [← this]
              · intro h; funext r; have := congrFun h r; rw [this]; simp
            by_cases h1 : P.uOf b x = u ∧ Ku' = Ku ∧ linHash Ku' (P.zUnchosenOf b x) = (fun r => xor (s r) (Cu r))
            · rw [if_pos ⟨h1.1, h1.2.1, hiff.mpr h1.2.2, rfl⟩, if_pos ⟨h1.2.2, h1.1, h1.2.1⟩]; ring
            · have h2 : ¬ (P.uOf b x = u ∧ Ku' = Ku ∧ (fun r => xor (s r) (linHash Ku' (P.zUnchosenOf b x) r)) = Cu ∧ Kc = Kc) := by
                rintro ⟨a, b', c, _⟩; exact h1 ⟨a, b', hiff.mp c⟩
              have h3 : ¬ (linHash Ku' (P.zUnchosenOf b x) = (fun r => xor (s r) (Cu r)) ∧ P.uOf b x = u ∧ Ku' = Ku) := by
                rintro ⟨c, a, b'⟩; exact h1 ⟨a, b', c⟩
              rw [if_neg h2, if_neg h3, mul_zero]
          · intro Kc' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hKc_sum, ← Finset.mul_sum]
      · intro s' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Compute Pcore.snd.pmf (u, Ku, Cu, Kc, Cc) = U(Cc) * U(Kc) * Phash.snd.pmf (u, Ku) * (2^(-ℓ))
    have hPcore_snd : ∀ (u : ViewUT P) (Ku : KeyT) (Cu : Fin P.ℓ → Bool) (Kc : KeyT) (Cc : Fin P.ℓ → Bool),
        Pcore.snd.pmf (u, Ku, Cu, Kc, Cc) =
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cu *
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
        (ProbDist.uniform (α := KeyT)).pmf Kc *
        Phash.snd.pmf (u, Ku) := by
      intro u Ku Cu Kc Cc
      have hsnd : Pcore.snd.pmf (u, Ku, Cu, Kc, Cc) = ∑ s : Fin P.ℓ → Bool, Pcore.pmf (s, (u, Ku, Cu, Kc, Cc)) := rfl
      rw [hsnd]
      simp_rw [hPcore_pmf]
      have hfactor : ∀ s : Fin P.ℓ → Bool,
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
          (ProbDist.uniform (α := KeyT)).pmf Kc *
          Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) =
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cu *
           (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
           (ProbDist.uniform (α := KeyT)).pmf Kc) *
          Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) := fun s => by
        simp [ProbDist.uniform]
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      -- Reindex s ↦ s ⊕ Cu
      let eXor : (Fin P.ℓ → Bool) ≃ (Fin P.ℓ → Bool) :=
        { toFun := fun s r => xor (s r) (Cu r)
          invFun := fun y r => xor (y r) (Cu r)
          left_inv := fun s => funext fun r => by simp
          right_inv := fun y => funext fun r => by simp }
      exact Equiv.sum_comp eXor (fun y => Phash.pmf (y, (u, Ku)))
    -- Now expand tvDistance Pcore (U × Pcore.snd) and sum out s, Cc, Kc!
    unfold tvDistance
    congr 1
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext s
      rw [Fintype.sum_prod_type]
      arg 2; ext u
      rw [Fintype.sum_prod_type]
      arg 2; ext Ku
      rw [Fintype.sum_prod_type]
      arg 2; ext Cu
      rw [Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, hPcore_pmf, hPcore_snd]
    -- Factor out U(s) * U(Cc) * U(Kc) inside |...|
    have hterm : ∀ (s : Fin P.ℓ → Bool) (u : ViewUT P) (Ku : KeyT) (Cu : Fin P.ℓ → Bool)
        (Kc : KeyT) (Cc : Fin P.ℓ → Bool),
        |(ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            (ProbDist.uniform (α := KeyT)).pmf Kc * Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
            ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cu * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
              (ProbDist.uniform (α := KeyT)).pmf Kc * Phash.snd.pmf (u, Ku))| =
        ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
          (ProbDist.uniform (α := KeyT)).pmf Kc) *
        |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)| := by
      intro s u Ku Cu Kc Cc
      have hu_eq : (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cu =
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) := by
        simp [ProbDist.uniform]
      rw [hu_eq]
      have hfactor :
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            (ProbDist.uniform (α := KeyT)).pmf Kc * Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
            ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) *
              (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
              (ProbDist.uniform (α := KeyT)).pmf Kc * Phash.snd.pmf (u, Ku)) =
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            (ProbDist.uniform (α := KeyT)).pmf Kc) *
          (Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (ProbDist.uniform.nonneg _) (ProbDist.uniform.nonneg _)) (ProbDist.uniform.nonneg _))]
    simp_rw [hterm]
    -- Sum out Cc (= 1), Kc (= 1), reindex Cu ↦ s ⊕ Cu, then sum out s (= 1)!
    have hinner : ∀ (s : Fin P.ℓ → Bool) (u : ViewUT P) (Ku : KeyT) (Cu : Fin P.ℓ → Bool),
        (∑ Kc : KeyT, ∑ Cc : Fin P.ℓ → Bool,
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            (ProbDist.uniform (α := KeyT)).pmf Kc) *
          |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|) =
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
        |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)| := by
      intro s u Ku Cu
      have h1 : ∀ Kc, (∑ Cc : Fin P.ℓ → Bool,
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            (ProbDist.uniform (α := KeyT)).pmf Kc) *
          |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|) =
          (ProbDist.uniform (α := KeyT)).pmf Kc *
          ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
           |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
             (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|) := by
        intro Kc
        have hrw : ∀ Cc : Fin P.ℓ → Bool,
            ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s * (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
              (ProbDist.uniform (α := KeyT)).pmf Kc) *
            |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
              (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)| =
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf Cc *
            ((ProbDist.uniform (α := KeyT)).pmf Kc *
             ((ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
              |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
                (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|)) := fun _ => by ring
        simp_rw [hrw, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
      simp_rw [h1, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
    simp_rw [hinner]
    have hreidx : ∀ s : Fin P.ℓ → Bool,
        (∑ u : ViewUT P, ∑ Ku : KeyT, ∑ Cu : Fin P.ℓ → Bool,
          (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
          |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|) =
        (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf s *
        ∑ p : (Fin P.ℓ → Bool) × (ViewUT P × KeyT),
          |Phash.pmf p - (ProbDist.uniform.prod Phash.snd).pmf p| := by
      intro s
      simp_rw [← Finset.mul_sum]
      congr 1
      let eXor : (Fin P.ℓ → Bool) ≃ (Fin P.ℓ → Bool) :=
        { toFun := fun Cu r => xor (s r) (Cu r)
          invFun := fun y r => xor (s r) (y r)
          left_inv := fun Cu => funext fun r => by simp
          right_inv := fun y => funext fun r => by simp }
      have hCu : ∀ u Ku, (∑ Cu : Fin P.ℓ → Bool,
          |Phash.pmf (fun r => xor (s r) (Cu r), (u, Ku)) -
            (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (fun r => xor (s r) (Cu r)) * Phash.snd.pmf (u, Ku)|) =
          ∑ y : Fin P.ℓ → Bool, |Phash.pmf (y, (u, Ku)) - (ProbDist.uniform.prod Phash.snd).pmf (y, (u, Ku))| :=
        fun u Ku => Equiv.sum_comp eXor (fun y => |Phash.pmf (y, (u, Ku)) - (ProbDist.uniform.prod Phash.snd).pmf (y, (u, Ku))|)
      simp_rw [hCu]
      conv_rhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext y
        rw [Fintype.sum_prod_type]
      trans (∑ u : ViewUT P, ∑ y : Fin P.ℓ → Bool, ∑ Ku : KeyT,
          |Phash.pmf (y, (u, Ku)) - (ProbDist.uniform.prod Phash.snd).pmf (y, (u, Ku))|)
      · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · exact Finset.sum_comm
    simp_rw [hreidx, ← Finset.sum_mul, (ProbDist.uniform (α := Fin P.ℓ → Bool)).sum_one, one_mul]
    rfl
  rw [hPun_eq, ← hPcore_tv]
  exact tvDistance_uniform_map_snd_le Pcore (fun p => P.reconstructVB b p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

/-! ### Part 2: Injectivity on `G_Alice`, Leftover Hash Lemma, and Alice's Privacy -/

/-- Good event for Alice's privacy: `GoodDec ∧ GoodDrop ∧ usedWt ≥ N m (p - η)`. -/
def G_Alice (P : ARParams) (b : Bool)
    (Ms : ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool)
    (rb : P.toProtocol.RB) (e : Fin P.n → Bool) : Prop :=
  P.GoodDec b Ms rb e ∧ P.GoodDrop b rb e ∧
    (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η) ≤ (P.usedWt e : ℝ)

/-- **Injectivity on `G_Alice`**: `(zUnchosenOf b x, uOf b x)` UNIQUELY determines `x : BaseT P`! -/
lemma baseT_injective_on_G_Alice (P : ARParams) (b : Bool) {x₁ x₂ : BaseT P}
    (hg₁ : P.G_Alice b x₁.2.1 x₁.2.2.1 x₁.2.2.2)
    (hg₂ : P.G_Alice b x₂.2.1 x₂.2.2.1 x₂.2.2.2)
    (hz : P.zUnchosenOf b x₁ = P.zUnchosenOf b x₂)
    (hu : P.uOf b x₁ = P.uOf b x₂) :
    x₁ = x₂ := by
  rcases x₁ with ⟨X₁, Ms₁, rb₁, e₁⟩
  rcases x₂ with ⟨X₂, Ms₂, rb₂, e₂⟩
  have hrb : rb₁ = rb₂ := congrArg Prod.fst hu
  have hy : P.yFullOf (X₁, Ms₁, rb₁, e₁) = P.yFullOf (X₂, Ms₂, rb₂, e₂) := congrArg (fun u => u.2.1) hu
  have hMs : Ms₁ = Ms₂ := congrArg (fun u => u.2.2.1) hu
  have hrep : P.replyOf b (X₁, Ms₁, rb₁, e₁) = P.replyOf b (X₂, Ms₂, rb₂, e₂) := congrArg (fun u => u.2.2.2) hu
  subst hrb; subst hMs
  -- Step 1: prePiOf is identical because reconstructPrePi only depends on (rb, yFull, Ms, hashes)!
  have hpre : P.prePiOf b (X₁, Ms₁, rb₁, e₁) = P.prePiOf b (X₂, Ms₁, rb₁, e₂) := by
    have h1 := P.reconstructPrePi_eq b (X₁, Ms₁, rb₁, e₁) (P.N * P.m + 1 + 2 * P.M) le_rfl
    have h2 := P.reconstructPrePi_eq b (X₂, Ms₁, rb₁, e₂) (P.N * P.m + 1 + 2 * P.M) le_rfl
    have hhashes : (P.replyOf b (X₁, Ms₁, rb₁, e₁)).2.2 = (P.replyOf b (X₂, Ms₁, rb₁, e₂)).2.2 :=
      congrArg (fun r => r.2.2) hrep
    change (P.toProtocol.execPrefix (fun _ => false) (fun _ => false) b
      (X₁, Ms₁, fun _ _ => false, fun _ _ => false) rb₁ e₁ (P.N * P.m + 1 + 2 * P.M) _).2.2 =
      (P.toProtocol.execPrefix (fun _ => false) (fun _ => false) b
      (X₂, Ms₁, fun _ _ => false, fun _ _ => false) rb₁ e₂ (P.N * P.m + 1 + 2 * P.M) _).2.2
    rw [← h1, ← h2, hy, hhashes]
  have hlab : P.labOf b (X₁, Ms₁, rb₁, e₁) = P.labOf b (X₂, Ms₁, rb₁, e₂) := by
    funext i; unfold labOf; rw [hpre]
  -- Helper: on GoodDec, labOf = treeSignalLabel ∘ idealSig
  have hlab_ideal : ∀ (X : Fin P.N → Fin P.m → Bool) (e : Fin P.n → Bool),
      P.GoodDec b Ms₁ rb₁ e →
      ∀ i : Fin P.N, P.labOf b (X, Ms₁, rb₁, e) i = treeSignalLabel (P.idealSig b rb₁ e i) := by
    intro X e hg i
    unfold labOf
    have hsig := P.real_signal_eq_ideal_on_GoodDec (fun _ => false) (fun _ => false) b
      (X, Ms₁, fun _ _ => false, fun _ _ => false) rb₁ e hg i
    have hstops : P.stopsFromPrefix (P.prePiOf b (X, Ms₁, rb₁, e)) i =
        P.stopsFromPrefix (P.toProtocol.Piof (fun _ => false) (fun _ => false) b
          (X, Ms₁, fun _ _ => false, fun _ _ => false) rb₁ e) i := by
      funext c; unfold stopsFromPrefix prePiOf PassiveOTProtocol.Piof
      have hidx : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < P.N * P.m + 1 + 2 * P.M := by
        have := (checkPos c).2; dsimp only [M, checks]; omega
      rw [dif_pos hidx, dif_pos (by dsimp only [toProtocol]; omega)]
      rw [P.execPrefix_pi_mono (fun _ => false) (fun _ => false) b
        (X, Ms₁, fun _ _ => false, fun _ _ => false) rb₁ e
        (P.N * P.m + 1 + 2 * P.M) P.toProtocol.numSteps (by dsimp only [toProtocol]; omega) le_rfl
        (P.N * P.m + 1 + 2 * (checkPos c).1 + 1) hidx]
    rw [hstops, hsig]
  -- Step 2: Show X₁ = X₂ block by block (cases on labOf i: some b, some (!b), none)!
  have hX : X₁ = X₂ := by
    funext i
    have hlab_i := congrFun hlab i
    cases hl : P.labOf b (X₁, Ms₁, rb₁, e₁) i with
    | none =>
      -- Drop block: abort = false by GoodDrop, recover via encodeDrop_recovers!
      have hdrop_len : ((List.finRange P.N).filter (fun j => decide (P.labOf b (X₁, Ms₁, rb₁, e₁) j = none))).length ≤ P.Dmax := by
        have hgd := hg₁.2.1; unfold GoodDrop at hgd
        have hfn : (fun j => decide (P.labOf b (X₁, Ms₁, rb₁, e₁) j = none)) =
            (fun j => decide (treeSignalLabel (P.idealSig b rb₁ e₁ j) = none)) := by
          funext j; rw [hlab_ideal X₁ e₁ hg₁.1 j]
        rwa [hfn]
      have habort : decide (P.Dmax < ((List.finRange P.N).filter (fun j => decide (P.labOf b (X₁, Ms₁, rb₁, e₁) j = none))).length) = false := by
        rw [decide_eq_false_iff_not]; omega
      have hdrop_eq := congrArg (fun r => r.2.1) hrep
      dsimp only [replyOf] at hdrop_eq
      rw [← hlab, habort] at hdrop_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hdrop_eq
      exact encodeDrop_recovers hdrop_len hdrop_eq (by rw [hl]; decide)
    | some c =>
      by_cases hcb : c = b
      · -- Chosen block: eBlocks e₁ i = 0 and eBlocks e₂ i = 0 by idealBlockExec_zero_error!
        rcases hcb with rfl
        have hzero : ∀ (X : Fin P.N → Fin P.m → Bool) (e : Fin P.n → Bool),
            P.GoodDec c Ms₁ rb₁ e → P.labOf c (X, Ms₁, rb₁, e) i = some c →
            P.eBlocks e i = fun _ => false := by
          intro X e hg hli
          rw [hlab_ideal X e hg i] at hli
          apply idealBlockExec_zero_error P.hd P.K P.root c true (P.eBlocks e i) (rb₁ i) _ _ hli
          · intro _; dsimp only [root, rootNode, PassiveOTProtocol.iidBernoulli]
            exact Finset.prod_pos fun u _ => by
              cases h : P.eBlocks e i u <;> simp [ProbDist.bernoulli, h] <;> linarith [P.hp0, P.hp_half]
          · intro _ _; dsimp only [root, rootNode, PassiveOTProtocol.iidBernoulli]
            exact Finset.prod_pos fun u _ => by
              cases h : P.eBlocks e i u <;> simp [ProbDist.bernoulli, h] <;> linarith [P.hp0, P.hp_half]
        have he1 : P.eBlocks e₁ i = fun _ => false := hzero X₁ e₁ hg₁.1 hl
        have he2 : P.eBlocks e₂ i = fun _ => false := hzero X₂ e₂ hg₂.1 (hlab_i.symm.trans hl)
        funext u
        have hlt_Nm : i.1 * P.m + u.1 < P.N * P.m := by
          have hi1 : i.1 + 1 ≤ P.N := i.2
          have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
          have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1
        have hyu := congrFun hy ⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩
        unfold yFullOf at hyu
        rw [dif_pos hlt_Nm, dif_pos hlt_Nm] at hyu
        have hdiv : (i.1 * P.m + u.1) / P.m = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt u.2, zero_add]
        have hmod : (i.1 * P.m + u.1) % P.m = u.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
        have hi_eq : (⟨(i.1 * P.m + u.1) / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt_Nm (mul_comm P.N P.m))⟩ : Fin P.N) = i :=
          Fin.ext hdiv
        have hu_eq : (⟨(i.1 * P.m + u.1) % P.m, Nat.mod_lt _ P.hm_pos⟩ : Fin P.m) = u := Fin.ext hmod
        have he1u : e₁ ⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩ = false := congrFun he1 u
        have he2u : e₂ ⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩ = false := congrFun he2 u
        dsimp only at hyu
        rw [hi_eq, hu_eq, he1u, he2u, Bool.xor_false, Bool.xor_false] at hyu
        exact hyu
      · -- Unchosen block: c = !b, recover via packMaskedBlocks_recovers!
        have hc_eq : c = !b := by cases c <;> cases b <;> simp_all
        subst hc_eq
        unfold zUnchosenOf at hz
        rw [← hlab] at hz
        have hi : decide (P.labOf b (X₁, Ms₁, rb₁, e₁) i = some (!b)) = true := by
          rw [hl]; exact decide_eq_true rfl
        exact packMaskedBlocks_recovers P.hm_pos hz hi
  subst hX
  -- Step 3: Show e₁ = e₂ from yFullOf (X₁, Ms₁, rb₁, e₁) = yFullOf (X₁, Ms₁, rb₁, e₂)!
  have he : e₁ = e₂ := by
    funext j
    have hyj := congrFun hy j
    unfold yFullOf at hyj
    by_cases hj : j.1 < P.N * P.m
    · rw [dif_pos hj, dif_pos hj] at hyj
      cases X₁ ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (mul_comm P.N P.m))⟩
              ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩ <;> cases h1 : e₁ j <;> cases h2 : e₂ j <;> simp_all
    · rw [dif_neg hj, dif_neg hj] at hyj; exact hyj
  subst he; rfl

/-- Pointwise probability bound on `iidBernoulli p n` when `usedWt e ≥ N * m * (p - η)`:
    `∏_{j < N*m} Bern(p)(e j) ≤ 2^(-N * m * (h(p) - η * log2 ((1 - p) / p)))`. -/
lemma used_bernoulli_prod_le (P : ARParams) (e : Fin P.n → Bool)
    (hwt : (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η) ≤ (P.usedWt e : ℝ)) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m),
      (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j)) ≤
    (2 : ℝ) ^ (-((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p))) := by
  have hp0 : 0 < P.p := P.hp0
  have h1mp : 0 < 1 - P.p := by linarith [P.hp_half]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set S := Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m)
  have hS_card : S.card = P.N * P.m := by
    let eIdx : { j : Fin P.n // j.1 < P.N * P.m } ≃ Fin (P.N * P.m) :=
      { toFun := fun j => ⟨j.1.1, j.2⟩
        invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 P.Nm_le_n⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eIdx, Fintype.card_fin]
  have hwt_eq : (S.filter (fun j => e j = true)).card = P.usedWt e := by
    unfold usedWt
    have hbij : (S.filter (fun j => e j = true)).card =
        (Finset.univ.filter (fun iu : Fin P.N × Fin P.m => P.eBlocks e iu.1 iu.2 = true)).card := by
      refine Finset.card_bij (fun j hj =>
          (⟨j.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 (mul_comm P.N P.m))⟩,
           ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩)) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold eBlocks
        have hidx : (j.1 / P.m) * P.m + j.1 % P.m = j.1 := by rw [mul_comm]; exact Nat.div_add_mod j.1 P.m
        have hfin : (⟨(j.1 / P.m) * P.m + j.1 % P.m, by rw [hidx]; exact j.2⟩ : Fin P.n) = j := Fin.ext hidx
        convert hj.2 using 2
      · intro j₁ _ j₂ _ heq
        have h1 := congrArg (fun p : Fin P.N × Fin P.m => p.1.1) heq
        have h2 := congrArg (fun p : Fin P.N × Fin P.m => p.2.1) heq
        dsimp only at h1 h2
        apply Fin.ext; rw [← Nat.div_add_mod j₁.1 P.m, ← Nat.div_add_mod j₂.1 P.m, h1, h2]
      · intro ⟨i, u⟩ hiu
        rw [Finset.mem_filter] at hiu
        have hlt_Nm : i.1 * P.m + u.1 < P.N * P.m := by
          have hi1 : i.1 + 1 ≤ P.N := i.2
          have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
          have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1
        refine ⟨⟨i.1 * P.m + u.1, lt_of_lt_of_le hlt_Nm P.Nm_le_n⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_Nm⟩, hiu.2⟩, ?_⟩
        ext
        · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ P.hm_pos, Nat.div_eq_of_lt u.2, zero_add]
        · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  -- Product = p^k * (1 - p)^(Nm - k)
  set k := P.usedWt e
  have hk_le : k ≤ P.N * P.m := by
    rw [← hwt_eq, ← hS_card]; exact Finset.card_filter_le _ _
  have hprod_eq : (∏ j ∈ S, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j)) =
      P.p ^ k * (1 - P.p) ^ (P.N * P.m - k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => e j = true)]
    have h1 : (∏ j ∈ S.filter (fun j => e j = true), (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j)) = P.p ^ k := by
      have : ∀ j ∈ S.filter (fun j => e j = true), (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) = P.p := by
        intro j hj; simp [(Finset.mem_filter.mp hj).2, ProbDist.bernoulli]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hwt_eq]
    have h2 : (∏ j ∈ S.filter (fun j => ¬ e j = true), (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j)) =
        (1 - P.p) ^ (P.N * P.m - k) := by
      have : ∀ j ∈ S.filter (fun j => ¬ e j = true), (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (e j) = 1 - P.p := by
        intro j hj; have hne := (Finset.mem_filter.mp hj).2
        cases he : e j <;> simp_all [ProbDist.bernoulli]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      have hcard_not : (S.filter (fun j => ¬ e j = true)).card = P.N * P.m - k := by
        have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun j => e j = true)
        omega
      rw [hcard_not]
    rw [h1, h2]
  rw [hprod_eq]
  -- Compare via Real.log!
  have hlhs_pos : 0 < P.p ^ k * (1 - P.p) ^ (P.N * P.m - k) := by positivity
  have hrhs_pos : 0 < (2 : ℝ) ^ (-((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p))) := by
    positivity
  rw [← Real.log_le_log_iff hlhs_pos hrhs_pos]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  rw [Nat.cast_sub hk_le, Nat.cast_mul]
  -- Expand binaryEntropy P.p and log2 ((1-p)/p)
  have hlog_ratio_nn : 0 ≤ Real.log ((1 - P.p) / P.p) :=
    Real.log_nonneg ((one_le_div hp0).mpr (by linarith [P.hp_half]))
  have hlog_ratio_eq : Real.log ((1 - P.p) / P.p) = Real.log (1 - P.p) - Real.log P.p :=
    Real.log_div (ne_of_gt h1mp) (ne_of_gt hp0)
  have hrhs_simp : -((P.N : ℝ) * (P.m : ℝ)) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p)) * Real.log 2 =
      ((P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log P.p +
      ((P.N : ℝ) * (P.m : ℝ) - (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log (1 - P.p) := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr h1mp), hlog_ratio_eq]
    field_simp [ne_of_gt hlog2]
    ring
  rw [hrhs_simp]
  have hdiff : ((k : ℝ) * Real.log P.p + ((P.N : ℝ) * (P.m : ℝ) - (k : ℝ)) * Real.log (1 - P.p)) -
      (((P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log P.p +
       ((P.N : ℝ) * (P.m : ℝ) - (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log (1 - P.p)) =
      -((k : ℝ) - (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log ((1 - P.p) / P.p) := by
    rw [hlog_ratio_eq]; ring
  have hnonpos : -((k : ℝ) - (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log ((1 - P.p) / P.p) ≤ 0 := by
    have : 0 ≤ ((k : ℝ) - (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)) * Real.log ((1 - P.p) / P.p) :=
      mul_nonneg (by linarith) hlog_ratio_nn
    linarith
  linarith

/-- **Alice's privacy TV bound** (via Lemma 1 `subdist_leftover_hash_lemma`):
    `TV(P_{S_{1-b}, V_B | B=b}, U_ℓ ⊗ P_{V_B | B=b}) ≤ δ_A + ½ √(2^(ℓ + replyBits - N m (h(p) - η log2((1-p)/p))))`. -/
theorem toProtocol_alice_tv_le (P : ARParams) (b : Bool) :
    let δA := ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if ¬ P.G_Alice b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
    let Pun := P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b
    tvDistance Pun (ProbDist.uniform.prod Pun.snd) ≤
      δA + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ P.ℓ * (2 : ℝ) ^ P.replyBits *
        (2 : ℝ) ^ (-((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p)))) := by
  dsimp only
  set KeyT := Fin P.ℓ → Fin (P.N * P.m) → Bool
  set Phash : ProbDist ((Fin P.ℓ → Bool) × (ViewUT P × KeyT)) :=
    (P.baseDist.prod (ProbDist.uniform (α := KeyT))).map fun p =>
      (linHash p.2 (P.zUnchosenOf b p.1), (P.uOf b p.1, p.2))
  refine le_trans (P.tvDistance_worldUnchosenView_le b) ?_
  -- Equivalence (Fin P.ℓ → Bool) ≃ Fin (2 ^ P.ℓ) for Lemma 1
  let eFin : (Fin P.ℓ → Bool) ≃ Fin (2 ^ P.ℓ) :=
    Fintype.equivFinOfCardEq (by simp)
  let F : KeyT → (Fin (P.N * P.m) → Bool) → Fin (2 ^ P.ℓ) := fun K z => eFin (linHash K z)
  have hF_2u : ∀ z z' : Fin (P.N * P.m) → Bool, z ≠ z' →
      ((Finset.univ.filter (fun K : KeyT => F K z = F K z')).card : ℝ) / (Fintype.card KeyT : ℝ) ≤
        ((2 : ℝ) ^ P.ℓ)⁻¹ := by
    intro z z' hne
    have hfilt : Finset.univ.filter (fun K : KeyT => F K z = F K z') =
        Finset.univ.filter (fun K : KeyT => linHash K z = linHash K z') := by
      ext K; simp [F]
    rw [hfilt]
    have h2u := linHash_two_universal (ℓ := P.ℓ) hne
    have hsum_eq : ((Finset.univ.filter (fun K : KeyT => linHash K z = linHash K z')).card : ℝ) / (Fintype.card KeyT : ℝ) =
        ∑ K : KeyT, if linHash K z = linHash K z' then (ProbDist.uniform (α := KeyT)).pmf K else 0 := by
      unfold ProbDist.uniform; dsimp only [KeyT]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
    rw [hsum_eq, h2u]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_rfl]
  -- Good subdistribution q(z, u)
  let q : (Fin (P.N * P.m) → Bool) → ViewUT P → ℝ := fun z u =>
    ∑ x : BaseT P,
      if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u
      then P.baseDist.pmf x else 0
  have hq_nn : ∀ z u, 0 ≤ q z u := fun z u =>
    Finset.sum_nonneg fun x _ => by split_ifs; exact P.baseDist.nonneg x; exact le_rfl
  have hq_sum_le : ∑ z : Fin (P.N * P.m) → Bool, ∑ u : ViewUT P, q z u ≤ 1 := by
    have hsum_eq : ∑ z : Fin (P.N * P.m) → Bool, ∑ u : ViewUT P, q z u =
        ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0 := by
      dsimp only [q]
      trans (∑ x : BaseT P, ∑ u : ViewUT P, ∑ z : Fin (P.N * P.m) → Bool,
          if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u
          then P.baseDist.pmf x else 0)
      · rw [Finset.sum_comm]
        trans (∑ u : ViewUT P, ∑ x : BaseT P, ∑ z : Fin (P.N * P.m) → Bool,
            if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u
            then P.baseDist.pmf x else 0)
        · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (P.uOf b x)]
      · rw [Finset.sum_eq_single (P.zUnchosenOf b x)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hne; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    calc ∑ x : BaseT P, (if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0)
        ≤ ∑ x : BaseT P, P.baseDist.pmf x := Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact P.baseDist.nonneg x
      _ = 1 := P.baseDist.sum_one
  -- δA equals baseDist mass of ¬ G_Alice
  set δA_base := ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0
  have hδA_eq : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
      if ¬ P.G_Alice b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
      then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) = δA_base := by
    -- Bijection WorldSpace ≃ (S0 × S1 × KeyT × KeyT) × BaseT
    let eW : PassiveOTProtocol.WorldSpace P.toProtocol ≃
        ((Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × KeyT × KeyT) × BaseT P :=
      { toFun := fun w => ((w.1, w.2.1, w.2.2.1.2.2.1, w.2.2.1.2.2.2), (w.2.2.1.1, w.2.2.1.2.1, w.2.2.2.1, w.2.2.2.2))
        invFun := fun p => (p.1.1, p.1.2.1, (p.2.1, p.2.2.1, p.1.2.2.1, p.1.2.2.2), p.2.2.2.1, p.2.2.2.2)
        left_inv := fun ⟨_, _, ⟨_, _, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    have hprob : ∀ a x, (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf (eW.symm (a, x)) =
        (ProbDist.uniform (α := (Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × KeyT × KeyT)).pmf a * P.baseDist.pmf x := by
      intro ⟨s0, s1, K0, K1⟩ ⟨X, Ms, rb, e⟩
      have hsymm : eW.symm ((s0, s1, K0, K1), (X, Ms, rb, e)) = (s0, s1, (X, Ms, K0, K1), rb, e) := rfl
      rw [hsymm]
      unfold PassiveOTProtocol.worldDist baseDist toProtocol
      dsimp only [ProbDist.prod, ProbDist.uniform, KeyT]
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, one_div]
      ring
    simp_rw [hprob]
    dsimp only [eW, Equiv.coe_fn_symm_mk, δA_base]
    have hpull : ∀ a, (∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2
        then (ProbDist.uniform (α := (Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × KeyT × KeyT)).pmf a * P.baseDist.pmf x else 0) =
        (ProbDist.uniform (α := (Fin P.ℓ → Bool) × (Fin P.ℓ → Bool) × KeyT × KeyT)).pmf a *
        (∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0) := by
      intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp_rw [hpull, ← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
  rw [hδA_eq]
  -- Step 1: Decompose TV(Phash, U × Phash.snd) ≤ δA_base + ½ ∑ |subdistHash - subdistUnif|
  have htv_split : tvDistance Phash (ProbDist.uniform.prod Phash.snd) ≤
      δA_base + (1 / 2 : ℝ) * ∑ y : Fin (2 ^ P.ℓ), ∑ u : ViewUT P, ∑ K : KeyT,
        |subdistHash q F y u K - subdistUnif (K := KeyT) q y u K| := by
    -- Reindex Phash's first coord via eFin
    have htv_eq : tvDistance Phash (ProbDist.uniform.prod Phash.snd) =
        (1 / 2 : ℝ) * ∑ y : Fin (2 ^ P.ℓ), ∑ u : ViewUT P, ∑ K : KeyT,
          |Phash.pmf (eFin.symm y, (u, K)) - (ProbDist.uniform.prod Phash.snd).pmf (eFin.symm y, (u, K))| := by
      unfold tvDistance; congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact (Equiv.sum_comp eFin.symm _).symm
    rw [htv_eq]
    -- Define bad_hash(y, u, K) and bad_unif(y, u, K)
    let badH : Fin (2 ^ P.ℓ) → ViewUT P → KeyT → ℝ := fun y u K =>
      (1 / (Fintype.card KeyT : ℝ)) * ∑ x : BaseT P,
        if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u
        then P.baseDist.pmf x else 0
    let badU : Fin (2 ^ P.ℓ) → ViewUT P → KeyT → ℝ := fun _ u _ =>
      (((2 : ℝ) ^ P.ℓ)⁻¹ / (Fintype.card KeyT : ℝ)) * ∑ x : BaseT P,
        if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.uOf b x = u then P.baseDist.pmf x else 0
    have hPhash_split : ∀ y u K,
        Phash.pmf (eFin.symm y, (u, K)) = subdistHash q F y u K + badH y u K := by
      intro y u K
      unfold subdistHash; dsimp only [Phash, ProbDist.map, ProbDist.prod, badH, q]
      rw [Fintype.sum_prod_type]
      have hKsum : ∀ x : BaseT P,
          (∑ K' : KeyT, if (linHash K' (P.zUnchosenOf b x), (P.uOf b x, K')) = (eFin.symm y, (u, K))
            then P.baseDist.pmf x * (ProbDist.uniform (α := KeyT)).pmf K' else 0) =
          (1 / (Fintype.card KeyT : ℝ)) *
            (if F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0) := by
        intro x
        rw [Finset.sum_eq_single K]
        · have hiff : ((linHash K (P.zUnchosenOf b x), (P.uOf b x, K)) = (eFin.symm y, (u, K))) ↔
              (F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u) := by
            simp only [Prod.mk.injEq, and_true, F]
            exact and_congr_left fun _ => ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [← h, Equiv.symm_apply_apply]⟩
          rw [if_congr hiff rfl rfl]
          simp only [ProbDist.uniform]; split_ifs <;> ring
        · intro K' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hKsum, ← Finset.mul_sum]
      have hgood_sum : (∑ z : Fin (P.N * P.m) → Bool,
          if F K z = y then ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u then P.baseDist.pmf x else 0 else 0) =
          ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0 := by
        have h1 : ∀ z : Fin (P.N * P.m) → Bool,
            (if F K z = y then ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u then P.baseDist.pmf x else 0 else 0) =
            ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ F K z = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0 := by
          intro z; split_ifs with hF
          · refine Finset.sum_congr rfl fun x _ => by simp [hF]
          · symm; exact Finset.sum_eq_zero fun x _ => by simp [hF]
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (P.zUnchosenOf b x)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hgood_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hg : P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 <;> simp [hg]
    have hUnif_split : ∀ y u K,
        (ProbDist.uniform.prod Phash.snd).pmf (eFin.symm y, (u, K)) = subdistUnif (K := KeyT) q y u K + badU y u K := by
      intro y u K
      unfold subdistUnif; dsimp only [ProbDist.prod, badU, q]
      have hcard_l : (Fintype.card (Fin P.ℓ → Bool) : ℝ) = (2 : ℝ) ^ P.ℓ := by simp
      have hU_val : (ProbDist.uniform (α := Fin P.ℓ → Bool)).pmf (eFin.symm y) = ((2 : ℝ) ^ P.ℓ)⁻¹ := by
        simp [ProbDist.uniform]
      rw [hU_val]
      -- Compute Phash.snd.pmf (u, K) = (1 / |KeyT|) * ∑ x, if uOf b x = u then baseDist x else 0
      have hsnd_eq : Phash.snd.pmf (u, K) =
          (1 / (Fintype.card KeyT : ℝ)) * ∑ x : BaseT P, if P.uOf b x = u then P.baseDist.pmf x else 0 := by
        unfold ProbDist.snd; dsimp only [Phash, ProbDist.map, ProbDist.prod]
        rw [Finset.sum_comm]
        have h1 : ∀ q' : BaseT P × KeyT,
            (∑ y' : Fin P.ℓ → Bool, if (linHash q'.2 (P.zUnchosenOf b q'.1), (P.uOf b q'.1, q'.2)) = (y', (u, K))
              then P.baseDist.pmf q'.1 * (ProbDist.uniform (α := KeyT)).pmf q'.2 else 0) =
            if P.uOf b q'.1 = u ∧ q'.2 = K then P.baseDist.pmf q'.1 * (ProbDist.uniform (α := KeyT)).pmf q'.2 else 0 := by
          intro q'
          rw [Finset.sum_eq_single (linHash q'.2 (P.zUnchosenOf b q'.1))]
          · simp
          · intro y' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h1' : (∑ q' : BaseT P × KeyT, ∑ y' : Fin P.ℓ → Bool,
            if (linHash q'.2 (P.zUnchosenOf b q'.1), (P.uOf b q'.1, q'.2)) = (y', (u, K))
            then P.baseDist.pmf q'.1 * (ProbDist.uniform (α := KeyT)).pmf q'.2 else 0) =
            ∑ q' : BaseT P × KeyT,
              if P.uOf b q'.1 = u ∧ q'.2 = K then P.baseDist.pmf q'.1 * (ProbDist.uniform (α := KeyT)).pmf q'.2 else 0 :=
          Finset.sum_congr rfl fun q' _ => h1 q'
        refine Eq.trans (Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun y' _ => ?_) (h1'.trans ?_)
        · by_cases h : (linHash q'.2 (P.zUnchosenOf b q'.1), (P.uOf b q'.1, q'.2)) = (y', (u, K)) <;>
            simp only [h, ↓reduceIte]
        · rw [Fintype.sum_prod_type]
          have h2 : ∀ x : BaseT P,
              (∑ K' : KeyT, if P.uOf b x = u ∧ K' = K then P.baseDist.pmf x * (ProbDist.uniform (α := KeyT)).pmf K' else 0) =
              (1 / (Fintype.card KeyT : ℝ)) * (if P.uOf b x = u then P.baseDist.pmf x else 0) := by
            intro x; rw [Finset.sum_eq_single K]
            · simp only [and_true, ProbDist.uniform]; split_ifs <;> ring
            · intro K' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h2]
          rw [← Finset.mul_sum]
      rw [hsnd_eq]
      have hq_u : (∑ z : Fin (P.N * P.m) → Bool, ∑ x : BaseT P,
          if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
          ∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.uOf b x = u then P.baseDist.pmf x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (P.zUnchosenOf b x)]
        · simp
        · intro z _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hq_u, ← mul_add, ← Finset.sum_add_distrib]
      have hcoef : ((2 : ℝ) ^ P.ℓ)⁻¹ * (1 / (Fintype.card KeyT : ℝ)) = ((2 : ℝ) ^ P.ℓ)⁻¹ / (Fintype.card KeyT : ℝ) := by ring
      rw [← mul_assoc, hcoef]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hg : P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 <;> simp [hg]
    have hbadH_sum : ∑ y : Fin (2 ^ P.ℓ), ∑ u : ViewUT P, ∑ K : KeyT, badH y u K = δA_base := by
      dsimp only [badH, δA_base]
      have hK : ∀ y u, (∑ K : KeyT, (1 / (Fintype.card KeyT : ℝ)) * ∑ x : BaseT P,
          if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
          (1 / (Fintype.card KeyT : ℝ)) * ∑ K : KeyT, ∑ x : BaseT P,
            if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0 :=
        fun _ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hK, ← Finset.mul_sum]
      -- Swap y, u inside K, x!
      have hswap : (∑ y : Fin (2 ^ P.ℓ), ∑ u : ViewUT P, ∑ K : KeyT, ∑ x : BaseT P,
          if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
          (Fintype.card KeyT : ℝ) * ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0 := by
        rw [Finset.sum_comm]
        trans (∑ u : ViewUT P, ∑ K : KeyT, ∑ y : Fin (2 ^ P.ℓ), ∑ x : BaseT P,
            if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0)
        · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        -- Move K out
        have h1 : (∑ u : ViewUT P, ∑ K : KeyT, ∑ y : Fin (2 ^ P.ℓ), ∑ x : BaseT P,
            if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
            ∑ K : KeyT, ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          have h2 : ∀ u : ViewUT P, (∑ y : Fin (2 ^ P.ℓ), ∑ x : BaseT P,
              if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ F K (P.zUnchosenOf b x) = y ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
              ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.uOf b x = u then P.baseDist.pmf x else 0 := by
            intro u; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (F K (P.zUnchosenOf b x))]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (P.uOf b x)]
          · simp
          · intro u _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hswap]
      have hK_pos : (0 : ℝ) < (Fintype.card KeyT : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      field_simp [ne_of_gt hK_pos]
    have hbadU_sum : ∑ y : Fin (2 ^ P.ℓ), ∑ u : ViewUT P, ∑ K : KeyT, badU y u K = δA_base := by
      dsimp only [badU, δA_base]
      have hK_pos : (0 : ℝ) < (Fintype.card KeyT : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ P.ℓ := by positivity
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hu_sum : (∑ u : ViewUT P, ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.uOf b x = u then P.baseDist.pmf x else 0) =
          ∑ x : BaseT P, if ¬ P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 then P.baseDist.pmf x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (P.uOf b x)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu_sum, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt hK_pos, ne_of_gt h2l_pos]
    have hpt : ∀ y u K,
        |Phash.pmf (eFin.symm y, (u, K)) - (ProbDist.uniform.prod Phash.snd).pmf (eFin.symm y, (u, K))| ≤
        |subdistHash q F y u K - subdistUnif (K := KeyT) q y u K| + badH y u K + badU y u K := by
      intro y u K
      rw [hPhash_split y u K, hUnif_split y u K]
      have h1 : 0 ≤ badH y u K := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs; exact P.baseDist.nonneg x; exact le_rfl)
      have h2 : 0 ≤ badU y u K := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs; exact P.baseDist.nonneg x; exact le_rfl)
      have heq : (subdistHash q F y u K + badH y u K) - (subdistUnif (K := KeyT) q y u K + badU y u K) =
          (subdistHash q F y u K - subdistUnif (K := KeyT) q y u K) + (badH y u K - badU y u K) := by ring
      rw [heq]
      calc |(subdistHash q F y u K - subdistUnif (K := KeyT) q y u K) + (badH y u K - badU y u K)|
          ≤ |subdistHash q F y u K - subdistUnif (K := KeyT) q y u K| + |badH y u K - badU y u K| := abs_add_le _ _
        _ ≤ |subdistHash q F y u K - subdistUnif (K := KeyT) q y u K| + (badH y u K + badU y u K) := by
            have : |badH y u K - badU y u K| ≤ badH y u K + badU y u K := by
              rw [abs_le]; constructor <;> linarith
            linarith
        _ = _ := by ring
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hpt y u K
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [hbadH_sum, hbadU_sum] at hsum
    linarith
  -- Step 2: Apply Lemma 1 (subdist_leftover_hash_lemma)
  have hlhl := subdist_leftover_hash_lemma q hq_nn hq_sum_le F hF_2u
  -- Step 3: Bound ∑ u, sup_z q z u using injectivity + used_bernoulli_prod_le!
  set exponent := -((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p))
  have hsup_bound : ∑ u : ViewUT P, Finset.univ.sup' Finset.univ_nonempty (fun z => q z u) ≤
      (2 : ℝ) ^ P.replyBits * (2 : ℝ) ^ exponent := by
    let MsT := ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool
    let rest := Finset.univ.filter (fun j : Fin P.n => ¬ j.1 < P.N * P.m)
    -- Pointwise bound on q z u for every z, u:
    have hq_le : ∀ (z : Fin (P.N * P.m) → Bool) (u : ViewUT P),
        q z u ≤
          ((2 : ℝ) ^ (P.N * P.m))⁻¹ * (Fintype.card MsT : ℝ)⁻¹ * P.toProtocol.Pb.pmf u.1 *
          (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j)) *
          (2 : ℝ) ^ exponent := by
      intro z u
      dsimp only [q]
      by_cases hex : ∃ x : BaseT P, P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u
      · obtain ⟨x₀, hg₀, hz₀, hu₀⟩ := hex
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos ⟨hg₀, hz₀, hu₀⟩]
          -- Evaluate baseDist.pmf x₀
          have hrb : x₀.2.2.1 = u.1 := congrArg Prod.fst hu₀
          have hy : P.yFullOf x₀ = u.2.1 := congrArg (fun v => v.2.1) hu₀
          have hMs : x₀.2.1 = u.2.2.1 := congrArg (fun v => v.2.2.1) hu₀
          have hcardX : (Fintype.card (Fin P.N → Fin P.m → Bool) : ℝ) = (2 : ℝ) ^ (P.N * P.m) := by
            simp [pow_mul, mul_comm]
          have hbern_split : (PassiveOTProtocol.iidBernoulli P.p P.hp0' P.hp1' P.n).pmf x₀.2.2.2 =
              (∏ j ∈ Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m),
                (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (x₀.2.2.2 j)) *
              (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j)) := by
            unfold PassiveOTProtocol.iidBernoulli; dsimp only
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin P.n => j.1 < P.N * P.m)]
            congr 1; refine Finset.prod_congr rfl fun j hj => ?_
            have hnot : ¬ j.1 < P.N * P.m := (Finset.mem_filter.mp hj).2
            have hyj := congrFun hy j
            unfold yFullOf at hyj; rw [dif_neg hnot] at hyj; rw [hyj]
          have hused_le := P.used_bernoulli_prod_le x₀.2.2.2 hg₀.2.2
          unfold baseDist; dsimp only [ProbDist.prod, ProbDist.uniform]
          simp only [one_div]
          rw [hcardX, hrb, hbern_split]
          have hnn : 0 ≤ ((2 : ℝ) ^ (P.N * P.m))⁻¹ * (Fintype.card MsT : ℝ)⁻¹ * P.toProtocol.Pb.pmf u.1 *
              (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (P.toProtocol.Pb.nonneg _))
              (Finset.prod_nonneg fun j _ => (ProbDist.bernoulli P.p P.hp0' P.hp1').nonneg _)
          have hmul := mul_le_mul_of_nonneg_left hused_le hnn
          have hring : ((2 : ℝ) ^ (P.N * P.m))⁻¹ * ((Fintype.card MsT : ℝ)⁻¹ * (P.toProtocol.Pb.pmf u.1 *
              ((∏ j ∈ Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m),
                  (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (x₀.2.2.2 j)) *
               (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j))))) =
              (((2 : ℝ) ^ (P.N * P.m))⁻¹ * (Fintype.card MsT : ℝ)⁻¹ * P.toProtocol.Pb.pmf u.1 *
                (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j))) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m),
                (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (x₀.2.2.2 j)) := by ring
          linarith
        · intro x _ hne
          rw [if_neg]; rintro ⟨hg, hz, hu⟩
          exact hne (P.baseT_injective_on_G_Alice b hg hg₀ (hz.trans hz₀.symm) (hu.trans hu₀.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : (∑ x : BaseT P, if P.G_Alice b x.2.1 x.2.2.1 x.2.2.2 ∧ P.zUnchosenOf b x = z ∧ P.uOf b x = u then P.baseDist.pmf x else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => if_neg fun h => hex ⟨x, h⟩
        rw [h0]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (P.toProtocol.Pb.nonneg _))
          (Finset.prod_nonneg fun j _ => (ProbDist.bernoulli P.p P.hp0' P.hp1').nonneg _)) (by positivity)
    have hsup_u : ∀ u : ViewUT P, Finset.univ.sup' Finset.univ_nonempty (fun z => q z u) ≤
        ((2 : ℝ) ^ (P.N * P.m))⁻¹ * (Fintype.card MsT : ℝ)⁻¹ * P.toProtocol.Pb.pmf u.1 *
        (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (u.2.1 j)) *
        (2 : ℝ) ^ exponent := fun u => Finset.sup'_le _ _ fun z _ => hq_le z u
    refine le_trans (Finset.sum_le_sum fun u _ => hsup_u u) ?_
    -- Evaluate sum over u = (rb, yFull, Ms, reply) = 2^replyBits * 2^exponent!
    conv_lhs =>
      rw [Fintype.sum_prod_type]
      arg 2; ext rb
      rw [Fintype.sum_prod_type]
      arg 2; ext yFull
      rw [Fintype.sum_prod_type]
    dsimp only
    -- Sum over reply (= card ReplyT = 2^replyBits)
    have hsum_rep : ∀ (rb : P.toProtocol.RB) (yFull : Fin P.n → Bool),
        (∑ _rep : ReplyT P,
          ((2 : ℝ) ^ (P.N * P.m))⁻¹ * (Fintype.card MsT : ℝ)⁻¹ * P.toProtocol.Pb.pmf rb *
          (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) * (2 : ℝ) ^ exponent) =
        ((2 : ℝ) ^ P.replyBits * (2 : ℝ) ^ exponent) *
          (P.toProtocol.Pb.pmf rb * (Fintype.card MsT : ℝ)⁻¹ *
           (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j))) := by
      intro rb yFull
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P.card_replyT, Nat.cast_pow, Nat.cast_ofNat]
      ring
    simp_rw [hsum_rep]
    simp_rw [← Finset.mul_sum (a := (2 : ℝ) ^ P.replyBits * (2 : ℝ) ^ exponent)]
    -- Sum over Ms (= 1), yFull (= 1), rb (= 1)!
    have hMs_sum : ∀ (rb : P.toProtocol.RB) (yFull : Fin P.n → Bool),
        (∑ _Ms : MsT, P.toProtocol.Pb.pmf rb * (Fintype.card MsT : ℝ)⁻¹ *
          (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j))) =
        P.toProtocol.Pb.pmf rb * (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) := by
      intro rb yFull
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card MsT : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
      field_simp [hpos]
    have hMs_eq : (∑ rb : P.toProtocol.RB, ∑ yFull : Fin P.n → Bool, ∑ _Ms : MsT,
          P.toProtocol.Pb.pmf rb * (Fintype.card MsT : ℝ)⁻¹ *
            (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j))) =
        ∑ rb : P.toProtocol.RB, ∑ yFull : Fin P.n → Bool,
          P.toProtocol.Pb.pmf rb * (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) :=
      Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun yFull _ => hMs_sum rb yFull
    rw [hMs_eq]
    have hy_sum : (∑ yFull : Fin P.n → Bool, ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) =
        (2 : ℝ) ^ (P.N * P.m) := by
      have hprod_all : ∀ yFull : Fin P.n → Bool,
          (∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) =
          ∏ j : Fin P.n, if j.1 < P.N * P.m then (1 : ℝ) else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j) := by
        intro yFull
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin P.n => j.1 < P.N * P.m)]
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m),
            if j.1 < P.N * P.m then (1 : ℝ) else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) = 1 :=
          Finset.prod_eq_one fun j hj => if_pos (Finset.mem_filter.mp hj).2
        have h2 : (∏ j ∈ rest, if j.1 < P.N * P.m then (1 : ℝ) else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) =
            ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j) :=
          Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_filter.mp hj).2
        rw [h1, one_mul, h2]
      simp_rw [hprod_all]
      rw [← Fintype.prod_sum (fun (j : Fin P.n) (bit : Bool) =>
        if j.1 < P.N * P.m then (1 : ℝ) else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf bit)]
      have hfac : ∀ j : Fin P.n,
          (∑ bit : Bool, if j.1 < P.N * P.m then (1 : ℝ) else (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf bit) =
          if j.1 < P.N * P.m then 2 else 1 := by
        intro j; split_ifs
        · simp
        · exact (ProbDist.bernoulli P.p P.hp0' P.hp1').sum_one
      simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun j : Fin P.n => j.1 < P.N * P.m)).card = P.N * P.m := by
        let eIdx : { j : Fin P.n // j.1 < P.N * P.m } ≃ Fin (P.N * P.m) :=
          { toFun := fun j => ⟨j.1.1, j.2⟩
            invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 P.Nm_le_n⟩, k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr eIdx, Fintype.card_fin]
      rw [hcard]
    have hy_cancel : ((2 : ℝ) ^ (P.N * P.m))⁻¹ *
        (∑ yFull : Fin P.n → Bool, ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j)) = 1 := by
      rw [hy_sum]; exact inv_mul_cancel₀ (by positivity)
    have hrb_one : (∑ rb : P.toProtocol.RB, ∑ yFull : Fin P.n → Bool,
          P.toProtocol.Pb.pmf rb * (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j))) = 1 := by
      have h1 : ∀ rb : P.toProtocol.RB,
          (∑ yFull : Fin P.n → Bool, P.toProtocol.Pb.pmf rb *
            (((2 : ℝ) ^ (P.N * P.m))⁻¹ * ∏ j ∈ rest, (ProbDist.bernoulli P.p P.hp0' P.hp1').pmf (yFull j))) =
          P.toProtocol.Pb.pmf rb := by
        intro rb
        rw [← Finset.mul_sum, ← Finset.mul_sum, hy_cancel, mul_one]
      simp_rw [h1]
      exact P.toProtocol.Pb.sum_one
    rw [hrb_one, mul_one]
  -- Combine Steps 1, 2, 3!
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ P.ℓ * ∑ u : ViewUT P, Finset.univ.sup' Finset.univ_nonempty (fun z => q z u)) ≤
      Real.sqrt ((2 : ℝ) ^ P.ℓ * (2 : ℝ) ^ P.replyBits * (2 : ℝ) ^ exponent) := by
    apply Real.sqrt_le_sqrt
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsup_bound (by positivity)
  linarith

/-- **Alice's privacy entropy bound** (via Lemma 2 `condEntropy_continuity_uniform`):
    For any `b : Bool`, if `εA` upper-bounds the RHS of `toProtocol_alice_tv_le`, then
    `I(S_{1-b}; V_B | B = b) ≤ ℓ - H(S_{1-b} | V_B, B = b) ≤ εA * ℓ + hTilde εA`. -/
theorem toProtocol_alice_entropy_le (P : ARParams) (b : Bool) {εA : ℝ}
    (hεA : tvDistance (P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b)
        (ProbDist.uniform.prod (P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b).snd) ≤ εA) :
    let Pun := P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b
    mutualInfo Pun ≤ (P.ℓ : ℝ) - condEntropy Pun ∧
    (P.ℓ : ℝ) - condEntropy Pun ≤ εA * (P.ℓ : ℝ) + hTilde εA := by
  dsimp only
  set Pun := P.toProtocol.worldUnchosenView P.p P.hp0' P.hp1' b
  have hε0 : 0 ≤ tvDistance Pun (ProbDist.uniform.prod Pun.snd) := tvDistance_nonneg _ _
  have hε1 : tvDistance Pun (ProbDist.uniform.prod Pun.snd) ≤ 1 := tvDistance_le_one _ _
  by_cases hℓ : P.ℓ = 0
  · -- When ℓ = 0, Fin 0 → Bool is a subsingleton so mutualInfo = 0 and condEntropy = 0!
    have hcard1 : Fintype.card (Fin P.ℓ → Bool) = 1 := by simp [hℓ]
    have hlog0 : log2 (Fintype.card (Fin P.ℓ → Bool) : ℝ) = 0 := by rw [hcard1]; simp [log2]
    have hH0 : shannonEntropy Pun.fst = 0 :=
      le_antisymm (by have := shannonEntropy_le_log2_card Pun.fst; linarith) (shannonEntropy_nonneg _)
    have hcond_nn : 0 ≤ condEntropy Pun := condEntropy_nonneg Pun
    have hmi_nn : 0 ≤ mutualInfo Pun := mutualInfo_nonneg Pun
    have hmi_eq : mutualInfo Pun = shannonEntropy Pun.fst - condEntropy Pun := by
      unfold mutualInfo condEntropy; ring
    have hcond0 : condEntropy Pun = 0 := by linarith
    have hmi0 : mutualInfo Pun = 0 := by linarith
    have hℓ_cast : (P.ℓ : ℝ) = 0 := by rw [hℓ]; rfl
    rw [hℓ_cast, hmi0, hcond0]; simp only [sub_self, mul_zero, zero_add, le_rfl, true_and]
    exact hTilde_nonneg (le_trans hε0 hεA)
  · have hℓ1 : 1 ≤ P.ℓ := Nat.pos_of_ne_zero hℓ
    have hcard2 : 2 ≤ Fintype.card (Fin P.ℓ → Bool) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hℓ1)
    have hcont := condEntropy_continuity_uniform Pun hcard2
    have hlog_card : log2 (Fintype.card (Fin P.ℓ → Bool) : ℝ) = (P.ℓ : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      unfold log2; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog2]
    rw [hlog_card] at hcont
    have hlog_sub_le : log2 ((Fintype.card (Fin P.ℓ → Bool) : ℝ) - 1) ≤ (P.ℓ : ℝ) := by
      rw [← hlog_card]; unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log ?_ (by linarith)) (le_of_lt (Real.log_pos (by norm_num)))
      have : (2 : ℝ) ≤ (Fintype.card (Fin P.ℓ → Bool) : ℝ) := by exact_mod_cast hcard2
      linarith
    have htv_le : tvDistance Pun (ProbDist.uniform.prod Pun.snd) * log2 ((Fintype.card (Fin P.ℓ → Bool) : ℝ) - 1) ≤
        εA * (P.ℓ : ℝ) := by
      have hlog_nn : 0 ≤ log2 ((Fintype.card (Fin P.ℓ → Bool) : ℝ) - 1) := by
        unfold log2; refine div_nonneg (Real.log_nonneg ?_) (le_of_lt (Real.log_pos (by norm_num)))
        have : (2 : ℝ) ≤ (Fintype.card (Fin P.ℓ → Bool) : ℝ) := by exact_mod_cast hcard2
        linarith
      exact mul_le_mul hεA hlog_sub_le hlog_nn (le_trans hε0 hεA)
    have hh_le : binaryEntropy (tvDistance Pun (ProbDist.uniform.prod Pun.snd)) ≤ hTilde εA :=
      le_trans (binaryEntropy_le_hTilde hε0 hε1) (hTilde_mono hε0 (le_trans hε0 hεA) hεA)
    exact ⟨hcont.1, by linarith [hcont.2]⟩

end ARParams

/-! ### Part 3: Main Achievability Theorems (Theorem 1, Corollary 1, Corollary 2) -/

/-- Elementary square-root upper bound on truncated binary entropy:
    `hTilde u ≤ (3 / ln 2) √u` for all `u ≥ 0`. -/
private lemma hTilde_le_div_log2_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    hTilde u ≤ (3 / Real.log 2) * Real.sqrt u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x := min u (1 / 2 : ℝ)
  have hx0 : 0 ≤ x := le_min hu (by norm_num)
  have hx_half : x ≤ 1 / 2 := min_le_right _ _
  have hx_u : x ≤ u := min_le_left _ _
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt u := Real.sqrt_le_sqrt hx_u
  suffices hx_bd : binaryEntropy x ≤ (3 / Real.log 2) * Real.sqrt x by
    unfold hTilde
    exact le_trans hx_bd (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  by_cases hx_zero : x = 0
  · rw [hx_zero]; simp [binaryEntropy_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have h1mx_pos : 0 < 1 - x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_x : -x * Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log ((Real.sqrt x)⁻¹) ≤ (Real.sqrt x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
      have h2 : -Real.log x = 2 * Real.log ((Real.sqrt x)⁻¹) := by
        rw [Real.log_inv, Real.log_sqrt (le_of_lt hx_pos)]; ring
      have h3 : -x * Real.log x = 2 * x * Real.log ((Real.sqrt x)⁻¹) := by
        calc -x * Real.log x = x * (-Real.log x) := by ring
          _ = x * (2 * Real.log ((Real.sqrt x)⁻¹)) := by rw [h2]
          _ = 2 * x * Real.log ((Real.sqrt x)⁻¹) := by ring
      rw [h3]
      have h4 : 2 * x * Real.log ((Real.sqrt x)⁻¹) ≤ 2 * x * (Real.sqrt x)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : 2 * x * (Real.sqrt x)⁻¹ = 2 * Real.sqrt x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
        calc 2 * x * (Real.sqrt x)⁻¹
            = 2 * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [hsq]
          _ = 2 * Real.sqrt x * (Real.sqrt x * (Real.sqrt x)⁻¹) := by ring
          _ = 2 * Real.sqrt x := by rw [mul_inv_cancel₀ (ne_of_gt hs_pos), mul_one]
      linarith
    have hlog_1mx : -(1 - x) * Real.log (1 - x) ≤ Real.sqrt x := by
      have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
      have h2 : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log ((1 - x)⁻¹) := by
        rw [Real.log_inv]; ring
      rw [h2]
      have h3 : (1 - x) * Real.log ((1 - x)⁻¹) ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt h1mx_pos)
      have h4 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt h1mx_pos), mul_one]; ring
      have h5 : x ≤ Real.sqrt x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
        have hs1 : Real.sqrt x ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      linarith
    have hbin : binaryEntropy x = (-x * Real.log x - (1 - x) * Real.log (1 - x)) / Real.log 2 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hx_pos), if_neg (not_le.mpr h1mx_pos)]
      ring
    rw [hbin, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2)

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`thm:achiev`, Alternating-Reserve Achievability)**:
    For any `p ∈ (0, 1/2)` and any block length `m ≥ 1` with `d_m = 1 - (1 - p)^m ≤ 1/4`,
    every rate `0 ≤ R < h(p) - (h(d_m) + 2 d_m) / (m (1 - 2 d_m))` is achieved by a single
    sequence of `0`-position-label protocols (with distinct channel uses) having exponentially
    vanishing error probability and exponentially vanishing TV and MI leakage to both parties. -/
theorem alternating_reserve_achievability {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) (hd : 1 - (1 - p) ^ m ≤ 1 / 4)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < binaryEntropy p -
      (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
        ((m : ℝ) * (1 - 2 * (1 - (1 - p) ^ m)))) :
    let hp0' : 0 ≤ p := le_of_lt hp0
    let hp1' : p ≤ 1 := by linarith
    PassiveOTProtocol.IsExpAchievablePosLabelRate p hp0' hp1' R := by
  dsimp only
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hm_pos_nat : 0 < m := hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d := 1 - (1 - p) ^ m
  have hd0 : 0 ≤ d := by
    have : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have h1m2d : 0 < 1 - 2 * d := by linarith
  set gap := binaryEntropy p - (binaryEntropy d + 2 * d) / ((m : ℝ) * (1 - 2 * d)) - R
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  -- Step 1: Choose K large enough so (2 * d)^K < gap / 4!
  have h2d_lt1 : 2 * d < 1 := by linarith
  have h2d_nn : 0 ≤ 2 * d := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K : ℕ, (2 * d) ^ K < gap / 4 := by
    have htend : Filter.Tendsto (fun k : ℕ => (2 * d) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h2d_nn h2d_lt1
    have hmem := htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < gap / 4))
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨K, hK⟩ := hmem
    exact ⟨K, hK K le_rfl⟩
  set K : ℕ := max 1 K0
  have hK_pos : 1 ≤ K := le_max_left 1 K0
  have hK : (2 * d) ^ K < gap / 4 := by
    have hpow : (2 * d) ^ K ≤ (2 * d) ^ K0 :=
      pow_le_pow_of_le_one h2d_nn (le_of_lt h2d_lt1) (le_max_right 1 K0)
    linarith
  -- Fix root and check list (independent of N, n, ℓ!)
  let rt := rootNode m hp0' hp1' hd
  let chks := checkOrder hd K rt
  set M_cnt := chks.length
  -- Step 2: Choose η > 0 small enough so η < 1/4 and ((M_cnt + m)/m + log2 ((1-p)/p)) * η < gap / 4!
  have hlog_ratio_nn : 0 ≤ log2 ((1 - p) / p) := by
    unfold log2; refine div_nonneg (Real.log_nonneg ?_) (le_of_lt hlog2)
    rw [one_le_div hp0]; linarith
  set C_η : ℝ := ((M_cnt : ℝ) + (m : ℝ)) / (m : ℝ) + log2 ((1 - p) / p)
  have hCη_pos : 0 < C_η := by
    dsimp only [C_η]
    have h1 : 0 < ((M_cnt : ℝ) + (m : ℝ)) / (m : ℝ) := div_pos (by positivity) hm_pos
    linarith
  set η : ℝ := min (1 / 8) (gap / (8 * C_η))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hη4 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_bound : C_η * η < gap / 4 := by
    have hle : η ≤ gap / (8 * C_η) := min_le_right _ _
    have h1 : C_η * η ≤ C_η * (gap / (8 * C_η)) := mul_le_mul_of_nonneg_left hle (le_of_lt hCη_pos)
    have h2 : C_η * (gap / (8 * C_η)) = gap / 8 := by field_simp [ne_of_gt hCη_pos]
    linarith
  -- Step 3: Minimum decay rate c_exp > 0 across all M_cnt checks, drop, lowWt, and hash collisions!
  let c_check : ℝ := Finset.univ.fold min 1 (fun t : Fin M_cnt => ARParams.checkDecayRate (chks.get t) η)
  have hc_check_pos : 0 < c_check := by
    have hlt : ∀ s : Finset (Fin M_cnt), 0 < s.fold min (1 : ℝ) (fun t => ARParams.checkDecayRate (chks.get t) η) := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s' _ ih
      rw [Finset.fold_insert_idem]
      exact lt_min (ARParams.checkDecayRate_pos (chks.get a) hη_pos) ih
    exact hlt Finset.univ
  have hc_check_le : ∀ t : Fin M_cnt, c_check ≤ ARParams.checkDecayRate (chks.get t) η := by
    intro t
    have hle : ∀ s : Finset (Fin M_cnt), t ∈ s →
        s.fold min (1 : ℝ) (fun t' => ARParams.checkDecayRate (chks.get t') η) ≤
          ARParams.checkDecayRate (chks.get t) η := by
      intro s
      refine Finset.induction_on s (fun h => absurd h (Finset.notMem_empty t)) ?_
      intro a s' _ ih ht
      rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih ht')
    exact hle Finset.univ (Finset.mem_univ t)
  set c_exp : ℝ := min c_check (min ((min η 1) ^ 2 / 4) (min (η * Real.log 2 / 2) ((m : ℝ) * gap * Real.log 2 / 8)))
  have hc_exp_pos : 0 < c_exp := by
    have hminη : 0 < min η 1 := lt_min hη_pos zero_lt_one
    exact lt_min hc_check_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- Step 4: Choose uniform exponential rate c = α / 4 and threshold N₀
  set α : ℝ := c_exp / (m : ℝ)
  have hα_pos : 0 < α := div_pos hc_exp_pos hm_pos
  set c : ℝ := α / 4
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  set C_tail : ℝ := ((2 * M_cnt + 3 : ℕ) : ℝ) * Real.exp c_exp
  have hCtail_pos : 0 < C_tail := by positivity
  set C_ent : ℝ := (3 / Real.log 2) * Real.sqrt (2 * C_tail)
  have hCent_nn : 0 ≤ C_ent := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      2 * C_tail * ((n : ℝ) + 1) * Real.exp (-(3 / 4 : ℝ) * α * (n : ℝ)) +
        C_ent * Real.exp (-c * (n : ℝ)) ≤ 1 := by
    have h34_pos : 0 < (3 / 4 : ℝ) * α := by positivity
    have htend1 : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have htend_mul : Filter.Tendsto (fun x : ℝ => (((3 / 4 : ℝ) * α) * x) * Real.exp (-(((3 / 4 : ℝ) * α) * x)))
        Filter.atTop (nhds 0) :=
      htend1.comp (Filter.tendsto_id.const_mul_atTop h34_pos)
    have htend_x : Filter.Tendsto (fun x : ℝ => x * Real.exp (-(3 / 4 : ℝ) * α * x)) Filter.atTop (nhds 0) := by
      have h := htend_mul.const_mul (1 / ((3 / 4 : ℝ) * α))
      simp only [mul_zero] at h
      refine h.congr fun x => ?_
      have : -(((3 / 4 : ℝ) * α) * x) = -(3 / 4 : ℝ) * α * x := by ring
      rw [this]; field_simp [ne_of_gt h34_pos]
    have htend_1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(3 / 4 : ℝ) * α * x)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop h34_pos)
      refine h.congr fun x => by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
    have htend_c : Filter.Tendsto (fun x : ℝ => Real.exp (-c * x)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc_pos)
      refine h.congr fun x => by dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
    have htend_tot : Filter.Tendsto (fun x : ℝ =>
        2 * C_tail * (x + 1) * Real.exp (-(3 / 4 : ℝ) * α * x) + C_ent * Real.exp (-c * x))
        Filter.atTop (nhds 0) := by
      have h1 := ((htend_x.add htend_1).const_mul (2 * C_tail)).add (htend_c.const_mul C_ent)
      simp only [add_zero, mul_zero] at h1
      refine h1.congr fun x => by ring
    have hmem := (htend_tot.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨N₁, hN₁⟩ := hmem
    exact ⟨N₁, fun n hn => le_of_lt (hN₁ n hn)⟩
  set N₂ : ℕ := m * (Nat.ceil (4 * (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / gap) + 1)
  refine ⟨hR0, c, hc_pos, max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set N : ℕ := n / m
  have hN_pos : 1 ≤ N := by
    dsimp only [N, N₂] at hnN2 ⊢
    have hm_le : m ≤ n := le_trans (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) hnN2
    exact Nat.div_pos hm_le hm_pos_nat
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_lt_N1m : n < (N + 1) * m := by
    dsimp only [N]; rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ n hm_pos_nat
  set ℓ : ℕ := Nat.floor ((n : ℝ) * R)
  have hmn : m ≤ n := by
    dsimp only [N₂] at hnN2
    exact le_trans (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) hnN2
  let P : ARParams :=
    { p := p, hp0 := hp0, hp_half := hp_half, m := m, hm := hm, hd := hd,
      K := K, hK := hK_pos, η := η, hη0 := hη_pos, hη4 := hη4,
      n := n, hmn := hmn, ℓ := ℓ }
  have hP_M : P.M = M_cnt := rfl
  have hP_N : P.N = N := rfl
  have hP_η : P.η = η := rfl
  have hexp_N_le : Real.exp (-(N : ℝ) * c_exp) ≤ Real.exp c_exp * Real.exp (-α * (n : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn_le : (n : ℝ) ≤ ((N : ℝ) + 1) * (m : ℝ) := by exact_mod_cast le_of_lt hn_lt_N1m
    have hdiv : (n : ℝ) / (m : ℝ) ≤ (N : ℝ) + 1 := (div_le_iff₀ hm_pos).mpr hn_le
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hc_exp_pos)
    dsimp only [α]
    have hring : c_exp * ((n : ℝ) / (m : ℝ)) = c_exp / (m : ℝ) * (n : ℝ) := by ring
    linarith
  have hGoodDec_b : ∀ b : Bool,
      (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
      (2 * M_cnt : ℝ) * Real.exp (-(N : ℝ) * c_exp) := by
    intro b
    refine le_trans (P.prob_not_GoodDec_le b) ?_
    have hterm : ∀ t : Fin P.M,
        Real.exp (-(P.N : ℝ) * ARParams.checkDecayRate (P.checks.get t) P.η) +
        (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) ≤ 2 * Real.exp (-(N : ℝ) * c_exp) := by
      intro t
      have h1 : Real.exp (-(P.N : ℝ) * ARParams.checkDecayRate (P.checks.get t) P.η) ≤ Real.exp (-(N : ℝ) * c_exp) := by
        apply Real.exp_le_exp.mpr
        have hc1 : c_exp ≤ ARParams.checkDecayRate (P.checks.get t) P.η :=
          le_trans (min_le_left _ _) (hc_check_le t)
        rw [hP_N]; nlinarith [hN_real_pos]
      have h2 : (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2) ≤ Real.exp (-(N : ℝ) * c_exp) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hc2 : c_exp ≤ η * Real.log 2 / 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [hP_N, hP_η]; nlinarith [hN_real_pos]
      linarith
    calc ∑ t : Fin P.M, (Real.exp (-(P.N : ℝ) * ARParams.checkDecayRate (P.checks.get t) P.η) + (2 : ℝ) ^ (-(P.N : ℝ) * P.η / 2))
        ≤ ∑ _t : Fin P.M, 2 * Real.exp (-(N : ℝ) * c_exp) := Finset.sum_le_sum fun t _ => hterm t
      _ = (P.M : ℝ) * (2 * Real.exp (-(N : ℝ) * c_exp)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * M_cnt : ℝ) * Real.exp (-(N : ℝ) * c_exp) := by rw [hP_M]; ring
  have hGoodDrop_b : ∀ b : Bool,
      (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDrop b w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
      Real.exp (-(N : ℝ) * c_exp) := by
    intro b
    refine le_trans (P.prob_not_GoodDrop_le b) (Real.exp_le_exp.mpr ?_)
    have hc : c_exp ≤ (min η 1) ^ 2 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hring : -(N : ℝ) * (min η 1) ^ 2 / 4 = -(N : ℝ) * ((min η 1) ^ 2 / 4) := by ring
    rw [hP_N, hP_η, hring]; nlinarith [hN_real_pos]
  have hLowWt :
      (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if (P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
      Real.exp (-(N : ℝ) * c_exp) := by
    refine le_trans P.prob_low_wt_le (Real.exp_le_exp.mpr ?_)
    have hc : c_exp ≤ (min η 1) ^ 2 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hring : -(N : ℝ) * (min η 1) ^ 2 / 4 = -(N : ℝ) * ((min η 1) ^ 2 / 4) := by ring
    rw [hP_N, hP_η, hring]; nlinarith [hN_real_pos]
  have hlhl_le : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ P.ℓ * (2 : ℝ) ^ P.replyBits *
      (2 : ℝ) ^ (-((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p)))) ≤
      Real.exp (-(N : ℝ) * c_exp) := by
    have hN_ge : 4 * (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / gap ≤ (N : ℝ) := by
      have h1 : Nat.ceil (4 * (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / gap) + 1 ≤ N := by
        dsimp only [N, N₂] at hnN2 ⊢
        exact (Nat.le_div_iff_mul_le hm_pos_nat).mpr (by rw [mul_comm]; exact hnN2)
      have h2 : (Nat.ceil (4 * (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / gap) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) h1
      exact le_trans (Nat.le_ceil _) h2
    have hround_le : (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (N : ℝ) ≤ gap / 4 := by
      rw [div_le_iff₀ hN_real_pos]
      have h := (div_le_iff₀ hgap_pos).mp hN_ge
      linarith
    have hℓ_le : (ℓ : ℝ) ≤ ((N : ℝ) + 1) * (m : ℝ) * R := by
      have h1 : (ℓ : ℝ) ≤ (n : ℝ) * R := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hR0)
      have h2 : (n : ℝ) ≤ ((N : ℝ) + 1) * (m : ℝ) := by exact_mod_cast le_of_lt hn_lt_N1m
      nlinarith
    have hrep := P.replyBits_div_N_le
    rw [hP_N, hP_M, hP_η] at hrep
    dsimp only [P, d] at hrep
    have hexp_sum : (ℓ : ℝ) + (P.replyBits : ℝ) - (N : ℝ) * (m : ℝ) * (binaryEntropy p - η * log2 ((1 - p) / p)) ≤
        -(N : ℝ) * (m : ℝ) * (gap / 4) := by
      have hrepN : (P.replyBits : ℝ) ≤ (N : ℝ) * ((binaryEntropy d + 2 * d) / (1 - 2 * d) +
          (m : ℝ) * (2 * d) ^ K + ((M_cnt : ℝ) + (m : ℝ)) * η + ((M_cnt : ℝ) + (m : ℝ) + 1) / (N : ℝ)) := by
        have := (div_le_iff₀ hN_real_pos).mp hrep
        linarith
      have hNm_pos : 0 < (N : ℝ) * (m : ℝ) := mul_pos hN_real_pos hm_pos
      have hdiv_le : ((ℓ : ℝ) + (P.replyBits : ℝ)) / ((N : ℝ) * (m : ℝ)) - (binaryEntropy p - η * log2 ((1 - p) / p)) ≤ -(gap / 4) := by
        have h1 : (ℓ : ℝ) / ((N : ℝ) * (m : ℝ)) ≤ R + R / (N : ℝ) := by
          rw [div_le_iff₀ hNm_pos]
          have : (R + R / (N : ℝ)) * ((N : ℝ) * (m : ℝ)) = ((N : ℝ) + 1) * (m : ℝ) * R := by
            field_simp [ne_of_gt hN_real_pos]
          linarith
        have h2 : (P.replyBits : ℝ) / ((N : ℝ) * (m : ℝ)) ≤
            (binaryEntropy d + 2 * d) / ((m : ℝ) * (1 - 2 * d)) + (2 * d) ^ K +
            (((M_cnt : ℝ) + (m : ℝ)) / (m : ℝ)) * η + (((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (N : ℝ) := by
          rw [div_le_iff₀ hNm_pos]
          have hring : ((binaryEntropy d + 2 * d) / ((m : ℝ) * (1 - 2 * d)) + (2 * d) ^ K +
              (((M_cnt : ℝ) + (m : ℝ)) / (m : ℝ)) * η + (((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (N : ℝ)) * ((N : ℝ) * (m : ℝ)) =
              (N : ℝ) * ((binaryEntropy d + 2 * d) / (1 - 2 * d) + (m : ℝ) * (2 * d) ^ K +
              ((M_cnt : ℝ) + (m : ℝ)) * η + ((M_cnt : ℝ) + (m : ℝ) + 1) / (N : ℝ)) := by
            field_simp [ne_of_gt hN_real_pos, ne_of_gt hm_pos, ne_of_gt h1m2d]
          linarith
        have hadd : ((ℓ : ℝ) + (P.replyBits : ℝ)) / ((N : ℝ) * (m : ℝ)) =
            (ℓ : ℝ) / ((N : ℝ) * (m : ℝ)) + (P.replyBits : ℝ) / ((N : ℝ) * (m : ℝ)) := add_div _ _ _
        have hCη_split : (((M_cnt : ℝ) + (m : ℝ)) / (m : ℝ)) * η + η * log2 ((1 - p) / p) = C_η * η := by
          dsimp only [C_η]; ring
        have hR_split : R / (N : ℝ) + (((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (N : ℝ) =
            (R + ((M_cnt : ℝ) + (m : ℝ) + 1) / (m : ℝ)) / (N : ℝ) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hNm_pos)
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hNm_pos)] at hmul
      linarith
    have hpow_eq : (2 : ℝ) ^ P.ℓ * (2 : ℝ) ^ P.replyBits *
        (2 : ℝ) ^ (-((P.N * P.m : ℕ) : ℝ) * (binaryEntropy P.p - P.η * log2 ((1 - P.p) / P.p))) =
        (2 : ℝ) ^ ((ℓ : ℝ) + (P.replyBits : ℝ) - (N : ℝ) * (m : ℝ) * (binaryEntropy p - η * log2 ((1 - p) / p))) := by
      rw [← Real.rpow_natCast (2 : ℝ) P.ℓ, ← Real.rpow_natCast (2 : ℝ) P.replyBits,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; rw [hP_N, hP_η]; dsimp only [P]; push_cast; ring
    rw [hpow_eq]
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) + (P.replyBits : ℝ) - (N : ℝ) * (m : ℝ) * (binaryEntropy p - η * log2 ((1 - p) / p)))) ≤
        Real.exp (-(N : ℝ) * c_exp) := by
      calc Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) + (P.replyBits : ℝ) - (N : ℝ) * (m : ℝ) * (binaryEntropy p - η * log2 ((1 - p) / p))))
          ≤ Real.sqrt ((2 : ℝ) ^ (-(N : ℝ) * (m : ℝ) * (gap / 4))) :=
            Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sum)
        _ = Real.exp ((-(N : ℝ) * (m : ℝ) * (gap / 4)) * Real.log 2 / 2) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow,
              ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (-(N : ℝ) * c_exp) := by
            apply Real.exp_le_exp.mpr
            have hc : c_exp ≤ (m : ℝ) * gap * Real.log 2 / 8 :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            nlinarith [hN_real_pos]
    have hnn : 0 ≤ Real.exp (-(N : ℝ) * c_exp) := le_of_lt (Real.exp_pos _)
    linarith
  -- Master exponential bound: 2 * C_tail * (n + 1) * exp(-α n) + C_ent * exp(-(α/2) n) ≤ exp(-c n)
  have hmaster_exp : 2 * C_tail * ((n : ℝ) + 1) * Real.exp (-α * (n : ℝ)) +
      C_ent * Real.exp (-(α / 2) * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (hN₁ n hnN1) (le_of_lt (Real.exp_pos (-c * (n : ℝ))))
    rw [one_mul, add_mul, mul_assoc (2 * C_tail * ((n : ℝ) + 1)), mul_assoc C_ent,
      ← Real.exp_add, ← Real.exp_add] at h1
    have he1 : -(3 / 4 : ℝ) * α * (n : ℝ) + -c * (n : ℝ) = -α * (n : ℝ) := by dsimp only [c]; ring
    have he2 : -c * (n : ℝ) + -c * (n : ℝ) = -(α / 2) * (n : ℝ) := by dsimp only [c]; ring
    rw [he1, he2] at h1
    exact h1
  have hexp_nn : 0 ≤ Real.exp (-(N : ℝ) * c_exp) := le_of_lt (Real.exp_pos _)
  have h1_le_n1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set ν := (1 / 2 : ℝ) * ∑ b : Bool,
      ∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0
  have hν_nn : 0 ≤ ν := by
    dsimp only [ν]; refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun w _ => ?_)
    by_cases hg : ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
    · rw [if_pos hg]; exact (P.toProtocol.worldDist P.p P.hp0' P.hp1').nonneg w
    · rw [if_neg hg]
  have hν_le_Ctail : ν ≤ C_tail * Real.exp (-α * (n : ℝ)) := by
    have h1 : ν ≤ (2 * M_cnt : ℝ) * Real.exp (-(N : ℝ) * c_exp) := by
      dsimp only [ν]; rw [Fintype.sum_bool]
      linarith [hGoodDec_b false, hGoodDec_b true]
    have h2 : (2 * M_cnt : ℝ) ≤ ((2 * M_cnt + 3 : ℕ) : ℝ) := by push_cast; linarith
    calc ν ≤ (2 * M_cnt : ℝ) * Real.exp (-(N : ℝ) * c_exp) := h1
      _ ≤ ((2 * M_cnt + 3 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * c_exp) := mul_le_mul_of_nonneg_right h2 hexp_nn
      _ ≤ ((2 * M_cnt + 3 : ℕ) : ℝ) * (Real.exp c_exp * Real.exp (-α * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_N_le (by positivity)
      _ = C_tail * Real.exp (-α * (n : ℝ)) := by dsimp only [C_tail]; ring
  set εA := ((2 * M_cnt + 3 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * c_exp)
  have hεA_nn : 0 ≤ εA := by positivity
  have hεA_le_Ctail : εA ≤ C_tail * Real.exp (-α * (n : ℝ)) := by
    calc εA ≤ ((2 * M_cnt + 3 : ℕ) : ℝ) * (Real.exp c_exp * Real.exp (-α * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_N_le (by positivity)
      _ = C_tail * Real.exp (-α * (n : ℝ)) := by dsimp only [C_tail]; ring
  have hAlice_tv : ∀ b : Bool, P.toProtocol.aliceTVLeakage p hp0' hp1' b ≤ εA := by
    intro b
    unfold PassiveOTProtocol.aliceTVLeakage
    refine le_trans (P.toProtocol_alice_tv_le b) ?_
    have hδA_le : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
        if ¬ P.G_Alice b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
        (2 * M_cnt : ℝ) * Real.exp (-(N : ℝ) * c_exp) + Real.exp (-(N : ℝ) * c_exp) + Real.exp (-(N : ℝ) * c_exp) := by
      have hub : (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
          if ¬ P.G_Alice b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
          then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) ≤
          (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
            if ¬ P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2 then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) +
          (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
            if ¬ P.GoodDrop b w.2.2.2.1 w.2.2.2.2 then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) +
          (∑ w : PassiveOTProtocol.WorldSpace P.toProtocol,
            if (P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η)
            then (P.toProtocol.worldDist P.p P.hp0' P.hp1').pmf w else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        have hnn := (P.toProtocol.worldDist P.p P.hp0' P.hp1').nonneg w
        by_cases hg : P.G_Alice b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
        · rw [if_neg (not_not.mpr hg)]; split_ifs <;> linarith
        · rw [if_pos hg]
          unfold ARParams.G_Alice at hg
          by_cases h1 : P.GoodDec b w.2.2.1.2.1 w.2.2.2.1 w.2.2.2.2
          · by_cases h2 : P.GoodDrop b w.2.2.2.1 w.2.2.2.2
            · have h3 : (P.usedWt w.2.2.2.2 : ℝ) < (P.N : ℝ) * (P.m : ℝ) * (P.p - P.η) := by
                by_contra hge; push_neg at hge; exact hg ⟨h1, h2, hge⟩
              rw [if_pos h3]; split_ifs <;> linarith
            · rw [if_pos h2]; split_ifs <;> linarith
          · rw [if_pos h1]; split_ifs <;> linarith
      linarith [hub, hGoodDec_b b, hGoodDrop_b b, hLowWt]
    have hcast : ((2 * M_cnt + 3 : ℕ) : ℝ) = (2 * M_cnt : ℝ) + 3 := by push_cast; ring
    dsimp only [εA]; rw [hcast]; linarith
  have hsqrt_exp : Real.sqrt (Real.exp (-α * (n : ℝ))) = Real.exp (-(α / 2) * (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have h2Ctail_exp_le : 2 * C_tail * Real.exp (-α * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
    have h1 : 2 * C_tail * Real.exp (-α * (n : ℝ)) ≤ 2 * C_tail * ((n : ℝ) + 1) * Real.exp (-α * (n : ℝ)) := by
      have : 2 * C_tail * 1 ≤ 2 * C_tail * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h1_le_n1 (by positivity)
      nlinarith [Real.exp_pos (-α * (n : ℝ))]
    have h2 : 0 ≤ C_ent * Real.exp (-(α / 2) * (n : ℝ)) := by positivity
    linarith
  refine ⟨ℓ, P.toProtocol, le_rfl, P.toProtocol_isPositionLabel, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Correctness: errProb ≤ ν ≤ exp(-c n)
    have herr : P.toProtocol.errProb p hp0' hp1' ≤ ν := P.toProtocol_errProb_le
    have hCtail_nn : 0 ≤ C_tail * Real.exp (-α * (n : ℝ)) := by positivity
    linarith
  · -- 2. Bob TV leakage: bobTVLeakage ≤ 2 ν ≤ exp(-c n)
    have hbob_tv : P.toProtocol.bobTVLeakage p hp0' hp1' ≤ 2 * ν := P.toProtocol_bob_tv_le
    linarith
  · -- 3. Bob MI leakage: bobLeakage ≤ hTilde (2 ν) ≤ C_ent * exp(-(α/2) n) ≤ exp(-c n)
    have hbob : P.toProtocol.bobLeakage p hp0' hp1' ≤ hTilde (2 * ν) := P.toProtocol_bobLeakage_le
    have hht : hTilde (2 * ν) ≤ (3 / Real.log 2) * Real.sqrt (2 * ν) :=
      hTilde_le_div_log2_mul_sqrt (by linarith)
    have hsq : Real.sqrt (2 * ν) ≤ Real.sqrt (2 * C_tail) * Real.exp (-(α / 2) * (n : ℝ)) := by
      rw [← hsqrt_exp, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * C_tail)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmul : (3 / Real.log 2) * Real.sqrt (2 * ν) ≤ C_ent * Real.exp (-(α / 2) * (n : ℝ)) := by
      dsimp only [C_ent]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hnn1 : 0 ≤ 2 * C_tail * ((n : ℝ) + 1) * Real.exp (-α * (n : ℝ)) := by positivity
    linarith
  · -- 4. Alice TV leakage: ∀ b, aliceTVLeakage b ≤ εA ≤ exp(-c n)
    intro b
    have htv := hAlice_tv b
    have hCtail_nn : 0 ≤ C_tail * Real.exp (-α * (n : ℝ)) := by positivity
    linarith
  · -- 5. Alice MI leakage: aliceLeakage ≤ εA * ℓ + hTilde εA ≤ exp(-c n)
    have haF := P.toProtocol_alice_entropy_le false (hAlice_tv false)
    have haT := P.toProtocol_alice_entropy_le true (hAlice_tv true)
    have hℓ_le_n : (ℓ : ℝ) ≤ (n : ℝ) := by
      have hR_le1 : R ≤ 1 := by
        have hh_le : binaryEntropy p ≤ 1 := binaryEntropy_le_one hp0' hp1'
        have hdef_nn : 0 ≤ (binaryEntropy d + 2 * d) / ((m : ℝ) * (1 - 2 * d)) :=
          div_nonneg (by linarith [binaryEntropy_nonneg d hd0 (by linarith)]) (mul_nonneg (le_of_lt hm_pos) (le_of_lt h1m2d))
        linarith
      have h1 : (ℓ : ℝ) ≤ (n : ℝ) * R := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hR0)
      exact le_trans h1 (mul_le_of_le_one_right (Nat.cast_nonneg n) hR_le1)
    have hεA_ℓ : εA * (ℓ : ℝ) ≤ 2 * C_tail * ((n : ℝ) + 1) * Real.exp (-α * (n : ℝ)) := by
      have h1 : εA * (ℓ : ℝ) ≤ (C_tail * Real.exp (-α * (n : ℝ))) * (n : ℝ) :=
        mul_le_mul hεA_le_Ctail hℓ_le_n (Nat.cast_nonneg ℓ) (by positivity)
      have h2 : C_tail * Real.exp (-α * (n : ℝ)) * (n : ℝ) ≤
          2 * C_tail * ((n : ℝ) + 1) * Real.exp (-α * (n : ℝ)) := by
        have hnn : 0 ≤ C_tail * Real.exp (-α * (n : ℝ)) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hht : hTilde εA ≤ C_ent * Real.exp (-(α / 2) * (n : ℝ)) := by
      have h1 := hTilde_le_div_log2_mul_sqrt hεA_nn
      have h2 : Real.sqrt εA ≤ Real.sqrt (2 * C_tail) * Real.exp (-(α / 2) * (n : ℝ)) := by
        rw [← hsqrt_exp, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * C_tail)]
        exact Real.sqrt_le_sqrt (by
          have hnn : 0 ≤ C_tail * Real.exp (-α * (n : ℝ)) := by positivity
          linarith only [hεA_le_Ctail, hnn])
      dsimp only [C_ent]; rw [mul_assoc]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hmiF : mutualInfo (P.toProtocol.worldUnchosenView p hp0' hp1' false) ≤ εA * (ℓ : ℝ) + hTilde εA :=
      le_trans haF.1 haF.2
    have hmiT : mutualInfo (P.toProtocol.worldUnchosenView p hp0' hp1' true) ≤ εA * (ℓ : ℝ) + hTilde εA :=
      le_trans haT.1 haT.2
    unfold PassiveOTProtocol.aliceLeakage
    linarith

/-- **Theorem 1 capacity lower bound** for `posLabelCapacity` (`R_lab(p)`):
    For any `p ∈ (0, 1/2)` and `m ≥ 1` with `d_m ≤ 1/4`,
    `h(p) - (h(d_m) + 2 d_m) / (m (1 - 2 d_m)) ≤ posLabelCapacity p`. -/
theorem alternating_reserve_posLabelCapacity_le {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) (hd : 1 - (1 - p) ^ m ≤ 1 / 4) :
    let hp0' : 0 ≤ p := le_of_lt hp0
    let hp1' : p ≤ 1 := by linarith
    binaryEntropy p -
      (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
        ((m : ℝ) * (1 - 2 * (1 - (1 - p) ^ m))) ≤
      PassiveOTProtocol.posLabelCapacity p hp0' hp1' := by
  dsimp only
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  set B := binaryEntropy p -
    (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
      ((m : ℝ) * (1 - 2 * (1 - (1 - p) ^ m)))
  have hbdd : BddAbove { R : ℝ | PassiveOTProtocol.IsAchievablePosLabelRate p hp0' hp1' R } := by
    refine ⟨(1 / 2 : ℝ) * hTilde (2 * p) + 4, fun R hR => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hR.isAchievableWeakPosLabelRate.2 1 one_pos
    set n := max 1 N₀
    have hn_pos : 0 < n := lt_of_lt_of_le one_pos (le_max_left 1 N₀)
    obtain ⟨ℓ, P, δ, hℓ_ge, hpos, hδ_le, htv_le, hent⟩ := hN₀ n (le_max_right 1 N₀)
    obtain ⟨A0, A1, hdisj, hcond⟩ := hpos
    have hbar := (PassiveOTProtocol.position_label_nonasymp_barrier hn_pos P hp0 hp_half A0 A1 hdisj
      (γ := δ) (lam := (n : ℝ) * 1) hcond (fun b => by linarith [hent b])).1
    have hbar2 := (PassiveOTProtocol.position_label_nonasymp_barrier hn_pos P hp0 hp_half A0 A1 hdisj
      (γ := δ) (lam := (n : ℝ) * 1) hcond (fun b => by linarith [hent b])).2
    have hgp_le : g_p p ((1 + tvDistance (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)) / 2) ≤ 1 := by
      unfold g_p
      set x := (1 + tvDistance (P.worldPiDist p hp0' hp1' false) (P.worldPiDist p hp0' hp1' true)) / 2
      have hx1 : x ≤ 1 := by dsimp only [x]; linarith
      split_ifs with hx0
      · have hht : hTilde (p / x) ≤ 1 := by
          unfold hTilde
          exact binaryEntropy_le_one (le_min (div_nonneg hp0' (le_of_lt hx0)) (by norm_num))
            (le_trans (min_le_right _ _) (by norm_num))
        have hht0 : 0 ≤ hTilde (p / x) := hTilde_nonneg (div_nonneg hp0' (le_of_lt hx0))
        nlinarith
      · norm_num
    have hR_le : R ≤ ((ℓ : ℝ) + 1) / (n : ℝ) := by
      have hfl : (n : ℝ) * R < (Nat.floor ((n : ℝ) * R) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hℓ_cast : (Nat.floor ((n : ℝ) * R) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]; linarith
    have hdiv_le : ((ℓ : ℝ) + 1) / (n : ℝ) ≤ (1 / 2 : ℝ) * hTilde (2 * p) + 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have h0 := hTilde_nonneg (by linarith : 0 ≤ 2 * p)
      nlinarith
    exact le_trans hR_le hdiv_le
  by_cases hB0 : B ≤ 0
  · have h0_mem : (0 : ℝ) ∈ { R : ℝ | PassiveOTProtocol.IsAchievablePosLabelRate p hp0' hp1' R } :=
      PassiveOTProtocol.isAchievablePosLabelRate_zero p hp0' hp1'
    exact le_trans hB0 (le_csSup hbdd h0_mem)
  · push_neg at hB0
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set R := max 0 (B - δ)
    have hR0 : 0 ≤ R := le_max_left _ _
    have hR_lt : R < B := max_lt hB0 (by linarith)
    have hR_mem : R ∈ { R' : ℝ | PassiveOTProtocol.IsAchievablePosLabelRate p hp0' hp1' R' } :=
      (alternating_reserve_achievability hp0 hp_half hm hd hR0 hR_lt).isAchievablePosLabelRate
    have hle : R ≤ PassiveOTProtocol.posLabelCapacity p hp0' hp1' := le_csSup hbdd hR_mem
    have : B - δ ≤ R := le_max_right _ _
    linarith

/-- **Corollary 1 (`cor:linear-deficit`)**:
    For every `ε > 0`, there exists `p₀ > 0` such that for all `p ∈ (0, p₀)`,
    every rate `0 ≤ R < h(p) - (c* + ε) p` is achieved by a single exponentially secure
    `0`-position-label protocol sequence (hence both passive OT and operational position-label OT),
    and in particular `h(p) - (c* + ε) p ≤ R_lab(p)`. -/
theorem cor_linear_deficit {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ p : ℝ, ∀ (hp0 : 0 < p) (hp_lt : p < p₀) (hp_half : p < 1 / 2),
      let hp0' : 0 ≤ p := le_of_lt hp0
      let hp1' : p ≤ 1 := by linarith
      (∀ R : ℝ, 0 ≤ R → R < binaryEntropy p - (cStar + ε) * p →
        PassiveOTProtocol.IsExpAchievablePosLabelRate p hp0' hp1' R) ∧
      binaryEntropy p - (cStar + ε) * p ≤ PassiveOTProtocol.posLabelCapacity p hp0' hp1' := by
  obtain ⟨p₀, hp₀_pos, hp₀⟩ := cor_linear_deficit_analytic hε
  refine ⟨p₀, hp₀_pos, fun p hp0 hp_lt hp_half => ?_⟩
  obtain ⟨m, hm, hd, hdef⟩ := hp₀ hp0 hp_lt
  refine ⟨fun R hR0 hR => alternating_reserve_achievability hp0 hp_half hm hd hR0 (by linarith), ?_⟩
  have hcap := alternating_reserve_posLabelCapacity_le hp0 hp_half hm hd
  linarith

/-- **Corollary 2 (`cor:lab-tight`, First-Order Characterization of `R_lab(p)`)**:
    For every `ε > 0`, there exists `p₀ > 0` such that for all `p ∈ (0, p₀)` with `p ≤ 1/4`,
    `p ≤ h(p) - R_lab(p) ≤ (c* + ε) p`,
    establishing `R_lab(p) = h(p) - Θ(p)` with exact first-order sandwich `1 ≤ (h(p) - R_lab(p))/p ≤ c* + o(1)`. -/
theorem cor_lab_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ p : ℝ, ∀ (hp0 : 0 < p) (hp_lt : p < p₀) (hp4 : p ≤ 1 / 4),
      let hp0' : 0 ≤ p := le_of_lt hp0
      let hp1' : p ≤ 1 := by linarith
      p ≤ binaryEntropy p - PassiveOTProtocol.posLabelCapacity p hp0' hp1' ∧
      binaryEntropy p - PassiveOTProtocol.posLabelCapacity p hp0' hp1' ≤ (cStar + ε) * p := by
  obtain ⟨p₀, hp₀_pos, hp₀⟩ := cor_linear_deficit hε
  refine ⟨p₀, hp₀_pos, fun p hp0 hp_lt hp4 => ?_⟩
  dsimp only
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hp_half : p < 1 / 2 := by linarith
  have hupper := (hp₀ p hp0 hp_lt hp_half).2
  have hRlab_le : PassiveOTProtocol.posLabelCapacity p hp0' hp1' ≤ (1 / 2 : ℝ) * binaryEntropy (2 * p) := by
    have hbar := PassiveOTProtocol.position_label_asymp_barrier hp0 hp_half
    rwa [hTilde_eq_of_le_half (by linarith : 2 * p ≤ 1 / 2)] at hbar
  have hhalf_le := half_binaryEntropy_two_mul_le hp0 hp4
  exact ⟨by linarith, by linarith⟩

/-- Normalized position-label deficit ratio `(h(p) - R_lab(p)) / p` on `(0, 1/4]`. -/
noncomputable def posLabelDeficitRatio (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p ≤ 1 / 4 then
    (binaryEntropy p - PassiveOTProtocol.posLabelCapacity p (le_of_lt h.1) (by linarith [h.2])) / p
  else 0

/-- **Corollary 2 (`cor:lab-tight`, explicit `liminf`/`limsup` form)**:
    `1 ≤ liminf_{p ↓ 0} (h(p) - R_lab(p)) / p ≤ limsup_{p ↓ 0} (h(p) - R_lab(p)) / p ≤ c*`. -/
theorem cor_lab_tight_liminf_limsup :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    1 ≤ Filter.liminf posLabelDeficitRatio l ∧
    Filter.liminf posLabelDeficitRatio l ≤ Filter.limsup posLabelDeficitRatio l ∧
    Filter.limsup posLabelDeficitRatio l ≤ cStar := by
  dsimp only
  set l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hne : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev_eps : ∀ ε > 0, ∀ᶠ p in l, 1 ≤ posLabelDeficitRatio p ∧ posLabelDeficitRatio p ≤ cStar + ε := by
    intro ε hε
    obtain ⟨p₀, hp₀_pos, hp₀⟩ := cor_lab_tight hε
    have hmem : Set.Ioo (0 : ℝ) (min p₀ (1 / 4)) ∈ l :=
      Ioo_mem_nhdsGT (lt_min hp₀_pos (by norm_num))
    filter_upwards [hmem] with p hp
    have hp0 : 0 < p := hp.1
    have hp_lt : p < p₀ := lt_of_lt_of_le hp.2 (min_le_left _ _)
    have hp4 : p ≤ 1 / 4 := le_trans (le_of_lt hp.2) (min_le_right _ _)
    have h := hp₀ p hp0 hp_lt hp4
    unfold posLabelDeficitRatio
    rw [dif_pos ⟨hp0, hp4⟩]
    exact ⟨(one_le_div hp0).mpr h.1, (div_le_iff₀ hp0).mpr h.2⟩
  have h1_ev : ∀ᶠ p in l, (1 : ℝ) ≤ posLabelDeficitRatio p :=
    (hev_eps 1 one_pos).mono fun _ h => h.1
  have hup1_ev : ∀ᶠ p in l, posLabelDeficitRatio p ≤ cStar + 1 :=
    (hev_eps 1 one_pos).mono fun _ h => h.2
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) l posLabelDeficitRatio :=
    ⟨1, h1_ev⟩
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) l posLabelDeficitRatio :=
    ⟨cStar + 1, hup1_ev⟩
  have hcobdd_below : Filter.IsCoboundedUnder (· ≥ ·) l posLabelDeficitRatio :=
    hbdd_above.isCoboundedUnder_ge
  have hcobdd_above : Filter.IsCoboundedUnder (· ≤ ·) l posLabelDeficitRatio :=
    hbdd_below.isCoboundedUnder_le
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.le_liminf_of_le hcobdd_below h1_ev
  · exact Filter.liminf_le_limsup hbdd_above hbdd_below
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact Filter.limsup_le_of_le hcobdd_above ((hev_eps ε hε).mono fun _ h => h.2)

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
