import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Tandem

/-!
# Theorem 1, Step 1: the tandem recursion (tandem-rec)

For a link `i < k`, a time `t` with `t + B ≤ T` and the block `X_r = X_{i, t+r}`, `r < B`:
`ψ(i+1, t+B) ≤ (1 - β_1) ψ(i+1, t) + Σ_{r<B} α_{r+1} ψ(i, t+r)` (with `ψ(0, ·) = 1`).

The noise block `N_{i, t..t+B-1}` is resampled (`blk`) to exhibit `Y = X ⊕ N` with `N`
independent of `(U, Z, X)` (`cond_primal`); strict causality and the independence of
`N_{i, 0..t-1}` from `(M, Y_i)` give the Markov step `Var(E[U | Z, W]) ≤ Var(E[U | W])`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

variable {m k T : ℕ}

/-! ### The noise block of link `i` at times `t, …, t+B-1` -/

section block

variable (i t B : ℕ)

/-- `c` belongs to the block. -/
abbrev inB (c : Fin k × Fin T) : Prop := (c.1 : ℕ) = i ∧ t ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) < t + B

theorem noiseW_split (p : ℝ) (F : Noise k T) :
    noiseW p F = (∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
        (if F c then p else 1 - p)) *
      ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (fun c => ¬ inB i t B c),
        (if F c then p else 1 - p) :=
  (Finset.prod_filter_mul_prod_filter_not _ _ _).symm

variable {i t B}

/-- Position of a block coordinate inside the block. -/
def idx (hB : 0 < B) (t : ℕ) (c : Fin k × Fin T) : Fin B := ⟨((c.2 : ℕ) - t) % B, Nat.mod_lt _ hB⟩

/-- The block coordinate at position `r`. -/
def bpos (hi : i < k) (htB : t + B ≤ T) (r : Fin B) : Fin k × Fin T :=
  (⟨i, hi⟩, ⟨t + r, by have := r.isLt; omega⟩)

variable (hB : 0 < B) (hi : i < k) (htB : t + B ≤ T)

theorem bpos_fst (r : Fin B) : ((bpos hi htB r).1 : ℕ) = i := rfl

theorem bpos_snd (r : Fin B) : ((bpos hi htB r).2 : ℕ) = t + r := rfl

theorem idx_bpos (r : Fin B) : idx hB t (bpos hi htB r) = r := by
  apply Fin.ext
  show ((t + (r : ℕ)) - t) % B = r
  rw [Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt r.isLt

theorem inB_bpos (r : Fin B) : inB i t B (bpos hi htB r) := by
  have := r.isLt
  refine ⟨bpos_fst hi htB r, ?_, ?_⟩ <;> rw [bpos_snd] <;> omega

theorem bpos_idx {c : Fin k × Fin T} (hc : inB i t B c) : bpos hi htB (idx hB t c) = c := by
  obtain ⟨h1, h2, h3⟩ := hc
  apply Prod.ext
  · exact Fin.ext h1.symm
  · apply Fin.ext
    show t + ((c.2 : ℕ) - t) % B = c.2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

include hi htB in
theorem prod_block (g : Fin B → ℝ) :
    ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B), g (idx hB t c) = ∏ r, g r := by
  apply Finset.prod_nbij' (idx hB t) (bpos hi htB)
  · intro c _; exact Finset.mem_univ _
  · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inB_bpos hi htB r⟩
  · intro c hc; exact bpos_idx hB hi htB (Finset.mem_filter.mp hc).2
  · intro r _; exact idx_bpos hB hi htB r
  · intro c _; rfl

variable (i t) in
/-- Replace the block of `N` by `n`. -/
def blk (N : Noise k T) (n : Word B) : Noise k T :=
  fun c => if inB i t B c then n (idx hB t c) else N c

/-- Extract the block of `N`. -/
def ext (N : Noise k T) : Word B := fun r => N (bpos hi htB r)

theorem blk_in (N : Noise k T) (n : Word B) {c : Fin k × Fin T} (hc : inB i t B c) :
    blk i t hB N n c = n (idx hB t c) := if_pos hc

theorem blk_out (N : Noise k T) (n : Word B) {c : Fin k × Fin T} (hc : ¬ inB i t B c) :
    blk i t hB N n c = N c := if_neg hc

theorem noiseW_blk (p : ℝ) (N : Noise k T) (n : Word B) :
    noiseW p N * noiseW p n = noiseW p (blk i t hB N n) * noiseW p (ext hi htB N) := by
  have e1 : ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
      (if N c then p else 1 - p) = noiseW p (ext hi htB N) :=
    calc ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B), (if N c then p else 1 - p)
        = ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
            (fun r => if N (bpos hi htB r) then p else 1 - p) (idx hB t c) :=
          Finset.prod_congr rfl fun c hc => by
            show _ = (if N (bpos hi htB (idx hB t c)) then p else 1 - p)
            rw [bpos_idx hB hi htB (Finset.mem_filter.mp hc).2]
      _ = ∏ r, (fun r => if N (bpos hi htB r) then p else 1 - p) r :=
          prod_block hB hi htB (fun r => if N (bpos hi htB r) then p else 1 - p)
      _ = noiseW p (ext hi htB N) := rfl
  have e2 : ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
      (if blk i t hB N n c then p else 1 - p) = noiseW p n :=
    calc ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
          (if blk i t hB N n c then p else 1 - p)
        = ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (inB i t B),
            (fun r => if n r then p else 1 - p) (idx hB t c) :=
          Finset.prod_congr rfl fun c hc => by
            show _ = (if n (idx hB t c) then p else 1 - p)
            rw [blk_in hB N n (Finset.mem_filter.mp hc).2]
      _ = ∏ r, (fun r => if n r then p else 1 - p) r :=
          prod_block hB hi htB (fun r => if n r then p else 1 - p)
      _ = noiseW p n := rfl
  have e3 : ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (fun c => ¬ inB i t B c),
      (if blk i t hB N n c then p else 1 - p) =
      ∏ c ∈ (univ : Finset (Fin k × Fin T)).filter (fun c => ¬ inB i t B c),
        (if N c then p else 1 - p) :=
    Finset.prod_congr rfl fun c hc => by
      rw [blk_out hB N n (Finset.mem_filter.mp hc).2]
  rw [noiseW_split i t B p N, noiseW_split i t B p (blk i t hB N n), e1, e2, e3]
  ring

variable (i t) in
/-- Resampling map for the block. -/
def bΦ (q : Omega m k T × Word B) : Omega m k T := (q.1.1, blk i t hB q.1.2 q.2)

/-- Complementary map. -/
def bΨ (q : Omega m k T × Word B) : Word B := ext hi htB q.1.2

include hi htB in
theorem pushes_blk (p : ℝ) :
    PushesTo (fun x : Omega m k T × Word B => wt p x.1 * noiseW p x.2) (bΦ i t hB) (wt p) := by
  apply pushes_of_involution (sum_noiseW p) (bΦ i t hB) (bΨ hi htB)
  · rintro ⟨⟨M, N⟩, n⟩
    show ((M, blk i t hB (blk i t hB N n) (ext hi htB N)), ext hi htB (blk i t hB N n)) =
      ((M, N), n)
    congr 1
    · congr 1
      funext c
      by_cases hc : inB i t B c
      · rw [blk_in hB _ _ hc]
        exact congrArg N (bpos_idx hB hi htB hc)
      · rw [blk_out hB _ _ hc, blk_out hB _ _ hc]
    · funext r
      show blk i t hB N n (bpos hi htB r) = n r
      rw [blk_in hB N n (inB_bpos hi htB r), idx_bpos hB hi htB r]
  · rintro ⟨⟨M, N⟩, n⟩
    show wt p (M, N) * noiseW p n =
      wt p (M, blk i t hB N n) * noiseW p (ext hi htB N)
    simp only [wt]
    rw [mul_assoc, mul_assoc, noiseW_blk hB hi htB p N n]

theorem nz_blk_ne (N : Noise k T) (n : Word B) {j : ℕ} (hj : j ≠ i) (s : Fin T) :
    nz (blk i t hB N n) j s = nz N j s := by
  unfold nz
  split_ifs with h
  · exact blk_out hB N n (fun hc => hj hc.1)
  · rfl

theorem nz_blk_early (N : Noise k T) (n : Word B) (s : Fin T) (hs : (s : ℕ) < t) :
    nz (blk i t hB N n) i s = nz N i s := by
  unfold nz
  split_ifs with h
  · exact blk_out hB N n (fun hc => by
      have : t ≤ (s : ℕ) := hc.2.1
      omega)
  · rfl

theorem nz_blk_in (N : Noise k T) (n : Word B) (s : Fin T) (hs1 : t ≤ (s : ℕ))
    (hs2 : (s : ℕ) < t + B) : nz (blk i t hB N n) i s = n (idx hB t ((⟨i, hi⟩ : Fin k), s)) := by
  rw [show nz (blk i t hB N n) i s = blk i t hB N n ((⟨i, hi⟩ : Fin k), s) from dif_pos hi]
  exact blk_in hB N n ⟨rfl, hs1, hs2⟩

end block

/-! ### Step 1 -/

section step

variable (S : Scheme m k T) (A : Finset (Fin m)) {i t B : ℕ} (hB : 0 < B) (hi : i < k)
  (htB : t + B ≤ T)

/-- `Z = Y_{i+1, 1}^t`. -/
def Zk (S : Scheme m k T) (i t : ℕ) (ω : Omega m k T) : Word T := mask t (recv S i ω)

/-- The block `X_r = X_{i, t+r}`. -/
def Xk (S : Scheme m k T) (hi : i < k) (htB : t + B ≤ T) (ω : Omega m k T) : Word B :=
  fun r => sent S i ω (bpos hi htB r).2

theorem sent_bΦ (q : Omega m k T × Word B) : sent S i (bΦ i t hB q) = sent S i q.1 :=
  sent_congr S i _ _ rfl (fun j' hj' s => nz_blk_ne hB _ _ (Nat.ne_of_lt hj') s)

theorem recv_bΦ_lt (q : Omega m k T × Word B) {j : ℕ} (hj : j < i) :
    recv S j (bΦ i t hB q) = recv S j q.1 :=
  recv_congr S j _ _ rfl (fun j' hj' s => nz_blk_ne hB _ _ (by omega) s)

theorem recv_bΦ_early (q : Omega m k T × Word B) (s : Fin T) (hs : (s : ℕ) < t) :
    recv S i (bΦ i t hB q) s = recv S i q.1 s := by
  rw [recv_eq, recv_eq, sent_bΦ]
  simp only [bΦ]
  rw [nz_blk_early hB _ _ s hs]

theorem recv_bΦ_in (q : Omega m k T × Word B) (s : Fin T) (hs1 : t ≤ (s : ℕ))
    (hs2 : (s : ℕ) < t + B) :
    recv S i (bΦ i t hB q) s = xor (sent S i q.1 s) (q.2 (idx hB t ((⟨i, hi⟩ : Fin k), s))) := by
  rw [recv_eq, sent_bΦ]
  simp only [bΦ]
  rw [nz_blk_in hB hi _ _ s hs1 hs2]

set_option maxHeartbeats 1000000 in
include hB in
/-- `ψ(i+1, t+B) = Var(E[U | Z, Y])` on the resampled space. -/
theorem psiN_tB {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psiN p S A i (t + B) = cvar (W2 p (wt p)) (fun q : Omega m k T × Word B => chi A q.1.1)
      (KY (Zk S i t) (Xk S hi htB)) := by
  unfold psiN
  rw [← cvar_push (pushes_blk hB hi htB p) (fun ω => chi A ω.1)
    (fun ω => mask (t + B) (recv S i ω))]
  change cvar (W2 p (wt p)) (fun q : Omega m k T × Word B => chi A q.1.1)
    (fun q => mask (t + B) (recv S i (bΦ i t hB q))) = _
  apply cvar_congr (fun q => mul_nonneg (wt_nonneg hp0 hp1 _) (noiseW_nonneg hp0 hp1 _)) _ _ _
    (fun zy : Word T × Word B => fun s : Fin T =>
      if (s : ℕ) < t then zy.1 s else
        if (s : ℕ) < t + B then zy.2 (idx hB t ((⟨i, hi⟩ : Fin k), s)) else false)
    (fun u : Word T => (mask t u, fun r => u (bpos hi htB r).2))
  · intro q
    funext s
    simp only [KY, Zk, Xk, xorW, mask]
    by_cases h1 : (s : ℕ) < t
    · rw [if_pos (show (s : ℕ) < t + B by omega), if_pos h1, if_pos h1,
        recv_bΦ_early S hB q s h1]
    · by_cases h2 : (s : ℕ) < t + B
      · rw [if_pos h2, if_neg h1, if_pos h2, recv_bΦ_in S hB hi q s (by omega) h2,
          bpos_idx hB hi htB (c := ((⟨i, hi⟩ : Fin k), s)) ⟨rfl, (show t ≤ (s : ℕ) by omega), h2⟩]
      · rw [if_neg h2, if_neg h1, if_neg h2]
  · intro q
    simp only [KY, Zk, Xk]
    apply Prod.ext
    · funext s
      simp only [mask]
      by_cases h1 : (s : ℕ) < t
      · rw [if_pos h1, if_pos h1, if_pos (show (s : ℕ) < t + B by omega),
          recv_bΦ_early S hB q s h1]
      · rw [if_neg h1, if_neg h1]
    · funext r
      have hr := r.isLt
      simp only [xorW, mask]
      rw [if_pos (show ((bpos hi htB r).2 : ℕ) < t + B by rw [bpos_snd]; omega),
        recv_bΦ_in S hB hi q (bpos hi htB r).2 (by rw [bpos_snd]; omega)
          (by rw [bpos_snd]; omega),
        show ((⟨i, hi⟩ : Fin k), (bpos hi htB r).2) = bpos hi htB r from rfl,
        idx_bpos hB hi htB r]
      rfl

theorem psiN_t_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psiN p S A i t = cvar (wt p) (fun ω => chi A ω.1) (KL (Zk S i t) (Xk S hi htB) 0) := by
  unfold psiN
  apply cvar_congr (wt_nonneg hp0 hp1) _ _ _ (fun zx : Word T × Word B => zx.1)
    (fun z : Word T => (z, mask 0 (fun _ : Fin B => false)))
  · intro ω; rfl
  · intro ω
    simp only [KL, Zk]
    rw [mask_zero (Xk S hi htB ω) (fun _ : Fin B => false)]

theorem sum_W2_chi (p : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ q : Omega m k T × (ι → Bool), W2 p (wt p) q * chi A q.1.1 =
      ∑ ω : Omega m k T, wt p ω * chi A ω.1 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [W2]
  have : ∑ n : ι → Bool, wt p ω * noiseW p n * chi A ω.1 =
      wt p ω * chi A ω.1 * ∑ n : ι → Bool, noiseW p n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [this, sum_noiseW, mul_one]

include hB in
/-- Eq. (cond-var). -/
theorem step_cond {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hD : DualOp p β) :
    psiN p S A i (t + B) - psiN p S A i t ≤
      ∑ j : Fin B, β j * (cvar (wt p) (fun ω => chi A ω.1)
          (KL (Zk S i t) (Xk S hi htB) ((j : ℕ) + 1)) -
        cvar (wt p) (fun ω => chi A ω.1) (KL (Zk S i t) (Xk S hi htB) (j : ℕ))) := by
  have hcp := cond_primal hp0 hp1 hβ hD (wt_nonneg hp0.le hp1.le) (fun ω : Omega m k T => chi A ω.1)
    (Zk S i t) (Xk S hi htB)
  rw [psiN_tB S A hB hi htB hp0.le hp1.le, psiN_t_eq S A hi htB hp0.le hp1.le]
  simp only [cvar]
  rw [sum_W2_chi A p]
  simp only [sub_sub_sub_cancel_right]
  exact hcp

theorem bound_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {κ : Type*} [DecidableEq κ]
    (K : Omega m k T → κ) : cvar (wt p) (fun ω => chi A ω.1) K ≤ 1 :=
  cvar_le_one hp0 hp1 A K

section merge

variable (i t : ℕ)

/-- Coordinates `(i, s)` with `s < t`. -/
abbrev inP (c : Fin k × Fin T) : Prop := (c.1 : ℕ) = i ∧ (c.2 : ℕ) < t

/-- Resample the noise of link `i` before time `t`. -/
def mΦ (q : Omega m k T × Noise k T) : Omega m k T :=
  (q.1.1, fun c => if inP i t c then q.2 c else q.1.2 c)

/-- Complementary map. -/
def mΨ (q : Omega m k T × Noise k T) : Noise k T := fun c => if inP i t c then q.1.2 c else q.2 c

theorem pushes_merge (p : ℝ) :
    PushesTo (fun x : Omega m k T × Noise k T => wt p x.1 * noiseW p x.2) (mΦ i t) (wt p) := by
  apply pushes_of_involution (sum_noiseW p) (mΦ i t) (mΨ i t)
  · rintro ⟨⟨M, N⟩, n⟩
    simp only [mΦ, mΨ]
    congr 2
    · funext c; (try simp only [mΦ, mΨ]); split_ifs <;> rfl
    · funext c; (try simp only [mΦ, mΨ]); split_ifs <;> rfl
  · rintro ⟨⟨M, N⟩, n⟩
    simp only [mΦ, mΨ, wt, noiseW]
    rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 2
    funext c
    split_ifs <;> ring

theorem nz_merge_ne (q : Omega m k T × Noise k T) {j : ℕ} (hj : j ≠ i) (s : Fin T) :
    nz (mΦ i t q).2 j s = nz q.1.2 j s := by
  unfold nz
  split_ifs with h
  · show (if inP i t ((⟨j, h⟩ : Fin k), s) then q.2 (⟨j, h⟩, s) else q.1.2 (⟨j, h⟩, s)) =
      q.1.2 (⟨j, h⟩, s)
    exact if_neg (show ¬ inP i t ((⟨j, h⟩ : Fin k), s) from fun hc => hj hc.1)
  · rfl

theorem nz_merge_early (q : Omega m k T × Noise k T) (hi : i < k) (s : Fin T)
    (hs : (s : ℕ) < t) : nz (mΦ i t q).2 i s = q.2 (⟨i, hi⟩, s) := by
  rw [show nz (mΦ i t q).2 i s = (mΦ i t q).2 ((⟨i, hi⟩ : Fin k), s) from dif_pos hi]
  show (if inP i t ((⟨i, hi⟩ : Fin k), s) then q.2 (⟨i, hi⟩, s) else q.1.2 (⟨i, hi⟩, s)) =
    q.2 (⟨i, hi⟩, s)
  exact if_pos (show inP i t ((⟨i, hi⟩ : Fin k), s) from ⟨rfl, hs⟩)

end merge

set_option maxHeartbeats 1000000 in
/-- Eq. (tandem-rec) bound for `i = i' + 1`: `Var(E[U | Z, X_1^{l+1}]) ≤ ψ(i'+1, t+l)`. -/
theorem bound_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i' : ℕ} (hi : i' + 1 < k)
    (htB : t + B ≤ T) (l : ℕ) (hl : l < B) :
    cvar (wt p) (fun ω => chi A ω.1) (KL (Zk S (i' + 1) t) (Xk S hi htB) (l + 1)) ≤
      psiN p S A i' (t + l) := by
  have hw := wt_nonneg (m := m) (k := k) (T := T) hp0 hp1
  set Wl : Omega m k T → Word T := fun ω => mask (t + l) (recv S i' ω) with hWl
  -- (a) causality: `X_1^{l+1}` is a function of `W`
  have ha : cvar (wt p) (fun ω => chi A ω.1) (KL (Zk S (i' + 1) t) (Xk S hi htB) (l + 1)) ≤
      cvar (wt p) (fun ω => chi A ω.1) (fun ω => (Zk S (i' + 1) t ω, Wl ω)) := by
    apply cvar_mono hw _ _ _ (fun zu : Word T × Word T =>
      (zu.1, fun r : Fin B => if (r : ℕ) < l + 1 then S.relay i' (bpos hi htB r).2 zu.2 else false))
    intro ω
    simp only [KL]
    apply Prod.ext
    · rfl
    · funext r
      simp only [mask, Xk, sent]
      split_ifs with hr
      · apply S.causal
        intro s hs
        have hs' := Fin.lt_iff_val_lt_val.mp hs
        rw [bpos_snd] at hs'
        simp only [hWl, mask]
        rw [if_pos (show (s : ℕ) < t + l by omega)]
      · rfl
  -- (b) the Markov step
  have hb : cvar (wt p) (fun ω => chi A ω.1) (fun ω => (Zk S (i' + 1) t ω, Wl ω)) ≤
      cvar (wt p) (fun ω => chi A ω.1) Wl := by
    rw [← cvar_push (pushes_merge (i' + 1) t p) (fun ω => chi A ω.1)
      (fun ω => (Zk S (i' + 1) t ω, Wl ω))]
    have hU : ((fun ω : Omega m k T => chi A ω.1) ∘ mΦ (i' + 1) t) =
        fun q : Omega m k T × Noise k T => chi A q.1.1 := rfl
    rw [hU]
    have hW2 : ∀ q : Omega m k T × Noise k T, 0 ≤ W2 p (wt p) q :=
      fun q => mul_nonneg (hw _) (noiseW_nonneg hp0 hp1 _)
    have hrec : ∀ q : Omega m k T × Noise k T, recv S i' (mΦ (i' + 1) t q) = recv S i' q.1 :=
      fun q => recv_congr S i' _ _ rfl (fun j' hj' s => nz_merge_ne (i' + 1) t q (by omega) s)
    calc cvar (fun x : Omega m k T × Noise k T => wt p x.1 * noiseW p x.2)
          (fun q : Omega m k T × Noise k T => chi A q.1.1)
          ((fun ω => (Zk S (i' + 1) t ω, Wl ω)) ∘ mΦ (i' + 1) t)
        ≤ cvar (W2 p (wt p)) (fun q : Omega m k T × Noise k T => chi A q.1.1)
            (fun q => (Wl q.1, q.2)) := by
          apply cvar_mono hW2 _ _ _ (fun un : Word T × Noise k T =>
            ((fun s : Fin T => if (s : ℕ) < t then
                xor (S.relay i' s un.1) (un.2 (⟨i' + 1, hi⟩, s)) else false), un.1))
          intro q
          simp only [Function.comp]
          apply Prod.ext
          · funext s
            simp only [Zk, mask]
            split_ifs with hs
            · simp only [recv]
              rw [hrec q, nz_merge_early (i' + 1) t q hi s hs]
              congr 1
              apply S.causal
              intro s' hs'
              have := Fin.lt_iff_val_lt_val.mp hs'
              simp only [hWl, mask]
              rw [if_pos (show (s' : ℕ) < t + l by omega)]
            · rfl
          · simp only [hWl]; rw [hrec q]
      _ = cvar (wt p) (fun ω => chi A ω.1) Wl :=
          cvar_indep (ι := Fin k × Fin T) p (wt p) (fun ω : Omega m k T => chi A ω.1) Wl
  exact ha.trans hb

/-- `Σ_{j<n} b_j (c_{j+1} - c_j) = Σ_{j<n} (b_j - b_{j+1}) c_{j+1} + b_n c_n - b_0 c_0`. -/
theorem abel_sum (b c : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, b j * (c (j + 1) - c j) =
      ∑ j ∈ range n, (b j - b (j + 1)) * c (j + 1) + b n * c n - b 0 * c 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- `β` extended by `0` beyond `B`. -/
noncomputable def βx {B : ℕ} (β : Fin B → ℝ) (j : ℕ) : ℝ := if h : j < B then β ⟨j, h⟩ else 0

/-- `ψ(i, s)` for the node `i` feeding link `i` (`ψ(0, ·) = 1`). -/
noncomputable def prevN (p : ℝ) (S : Scheme m k T) (A : Finset (Fin m)) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | i' + 1, s => psiN p S A i' s

include hB hi htB in
/-- **Eq. (tandem-rec)**. -/
theorem tandem_rec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hanti : ∀ j : ℕ, j + 1 < B → βx β (j + 1) ≤ βx β j) (hD : DualOp p β) :
    psiN p S A i (t + B) ≤ (1 - βx β 0) * psiN p S A i t +
      ∑ j ∈ range B, (βx β j - βx β (j + 1)) * prevN p S A i (t + j) := by
  set C : ℕ → ℝ := fun l => cvar (wt p) (fun ω => chi A ω.1) (KL (Zk S i t) (Xk S hi htB) l)
    with hC
  have h1 : psiN p S A i (t + B) - psiN p S A i t ≤ ∑ j : Fin B, β j * (C ((j : ℕ) + 1) - C j) :=
    step_cond S A hB hi htB hp0 hp1 hβ hD
  have h2 : ∑ j : Fin B, β j * (C ((j : ℕ) + 1) - C j) =
      ∑ j ∈ range B, βx β j * (C (j + 1) - C j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => βx β j * (C (j + 1) - C j)) B]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [βx, dif_pos j.isLt]
  have hC0 : C 0 = psiN p S A i t := (psiN_t_eq S A hi htB hp0.le hp1.le).symm
  have hβB : βx β B = 0 := by simp [βx]
  rw [h2, abel_sum, hβB, zero_mul, add_zero, hC0] at h1
  have hα : ∀ j ∈ range B, 0 ≤ βx β j - βx β (j + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hjB : j + 1 < B
    · linarith [hanti j hjB]
    · have : j + 1 = B := by omega
      rw [this, hβB]
      simp only [βx, dif_pos hj', sub_zero]
      exact (hβ _).le
  have h4 : ∑ j ∈ range B, (βx β j - βx β (j + 1)) * C (j + 1) ≤
      ∑ j ∈ range B, (βx β j - βx β (j + 1)) * prevN p S A i (t + j) := by
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hα j hj)
    have hj' := Finset.mem_range.mp hj
    cases i with
    | zero => exact bound_zero A hp0.le hp1.le _
    | succ i' => exact bound_succ S A hp0.le hp1.le hi htB j hj'
  linarith

end step

end InfoTheory.PaperProofs.InformationVelocityBscTandem
