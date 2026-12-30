import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.CondPrimal

/-!
# The tandem model (Section II) and basic facts used in the proof of Theorem 1

* `Scheme m k T`: a deterministic `k`-hop scheme for `m`-bit messages with horizon `T`.
  Node `0` sends `enc t M` at time `t`; node `i+1` sends `relay i t y` where `y` is the sequence
  it receives; `relay i t y` depends only on `y s`, `s < t` (strict causality, no feedback).
  Node `k` outputs `dec y`.
* `Omega m k T = {0,1}^m × {0,1}^{k × T}` carries the uniform message and the link noises,
  with weight `wt p` (uniform message, i.i.d. `Bern(p)` noise).
* `recv S i ω` is the sequence received by node `i+1` (over link `i`), `sent S i ω` the sequence
  sent by node `i`.
* `psiN p S A i t = Var(E[χ_A(M) | Y_{i+1,1}^t])`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-! ### Generic resampling and independence -/

section resample

variable {Ω : Type*} [Fintype Ω] {A : Type*} [Fintype A]

theorem pushes_of_involution {w : Ω → ℝ} {q : A → ℝ} (hq : ∑ a, q a = 1)
    (φ : Ω × A → Ω) (ψ : Ω × A → A) (hinv : ∀ x, (φ (φ x, ψ x), ψ (φ x, ψ x)) = x)
    (hwt : ∀ x, w x.1 * q x.2 = w (φ x) * q (ψ x)) :
    PushesTo (fun x : Ω × A => w x.1 * q x.2) φ w := by
  intro F
  have hσ : Function.Involutive (fun x : Ω × A => (φ x, ψ x)) := hinv
  calc ∑ x : Ω × A, w x.1 * q x.2 * F (φ x)
      = ∑ x : Ω × A, (fun y : Ω × A => w y.1 * q y.2 * F y.1)
          ((fun x : Ω × A => (φ x, ψ x)) x) :=
        Finset.sum_congr rfl fun x _ => by simp only; rw [hwt x]
    _ = ∑ x : Ω × A, w x.1 * q x.2 * F x.1 :=
        Equiv.sum_comp (Function.Involutive.toPerm _ hσ)
          (fun y : Ω × A => w y.1 * q y.2 * F y.1)
    _ = ∑ ω, w ω * F ω := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have : ∑ a, w ω * q a * F ω = w ω * F ω * ∑ a, q a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, hq, mul_one]

end resample

section indep

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem T4 (s a c : ℝ) : (s * a) ^ 2 / (s * c) = s * (a ^ 2 / c) := by
  by_cases hs : s = 0
  · simp [hs]
  · have h := mul_inv_cancel₀ hs
    simp only [div_eq_mul_inv, mul_inv, mul_pow]
    linear_combination (a ^ 2 * c⁻¹ * s) * h

theorem fnum_indep (p : ℝ) (w U : Ω → ℝ) (K : Ω → κ) (k : κ) (n : ι → Bool) :
    fnum (W2 p w) (fun q : Ω × (ι → Bool) => U q.1) (fun q => (K q.1, q.2)) (k, n)
      = noiseW p n * fnum w U K k := by
  unfold fnum
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [W2]
  by_cases hk : K ω = k
  · rw [if_pos hk, Finset.sum_eq_single n]
    · simp only [hk, eq_self_iff_true, if_true]; ring
    · intro n' _ hn'; simp [hn']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk, mul_zero]
    exact Finset.sum_eq_zero fun n' _ => by simp [hk]

theorem fden_indep (p : ℝ) (w : Ω → ℝ) (K : Ω → κ) (k : κ) (n : ι → Bool) :
    fden (W2 p w) (fun q : Ω × (ι → Bool) => (K q.1, q.2)) (k, n) = noiseW p n * fden w K k := by
  rw [fden_eq_fnum_one, fden_eq_fnum_one]
  exact fnum_indep p w (fun _ => 1) K k n

/-- Conditioning on independent noise does not change `Var(E[U | K])`. -/
theorem cvar_indep (p : ℝ) (w U : Ω → ℝ) (K : Ω → κ) :
    cvar (W2 p w) (fun q : Ω × (ι → Bool) => U q.1) (fun q => (K q.1, q.2)) = cvar w U K := by
  unfold cvar
  congr 1
  · rw [sum_sq_cexp, sum_sq_cexp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [fnum_indep, fden_indep, T4]
    rw [← Finset.sum_mul, sum_noiseW, one_mul]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [W2]
    have : ∑ n : ι → Bool, w ω * noiseW p n * U ω = w ω * U ω * ∑ n : ι → Bool, noiseW p n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [this, sum_noiseW, mul_one]

end indep

/-! ### The model -/

/-- A deterministic `k`-hop scheme for `m`-bit messages with horizon `T` (Section II). -/
structure Scheme (m k T : ℕ) where
  /-- `X_{0,t} = enc t M`. -/
  enc : Fin T → (Fin m → Bool) → Bool
  /-- `X_{i+1,t} = relay i t Y_{i+1}`. -/
  relay : ℕ → Fin T → (Fin T → Bool) → Bool
  /-- `M̂ = dec Y_k`. -/
  dec : (Fin T → Bool) → (Fin m → Bool)
  /-- Strict causality: `relay i t y` depends only on `y_s`, `s < t`. -/
  causal : ∀ (i : ℕ) (t : Fin T) (y y' : Fin T → Bool),
    (∀ s : Fin T, s < t → y s = y' s) → relay i t y = relay i t y'

/-- Link noises `N_{i,t}`, `i < k`, `t < T`. -/
abbrev Noise (k T : ℕ) := Fin k × Fin T → Bool

/-- Sample space: message and link noises. -/
abbrev Omega (m k T : ℕ) := (Fin m → Bool) × Noise k T

/-- `N_{i,t}` (zero outside the `k` links). -/
def nz {k T : ℕ} (N : Noise k T) (i : ℕ) (t : Fin T) : Bool :=
  if h : i < k then N (⟨i, h⟩, t) else false

variable {m k T : ℕ}

/-- `recv S i ω t = Y_{i+1,t}`, received over link `i`. -/
def recv (S : Scheme m k T) : ℕ → Omega m k T → Fin T → Bool
  | 0, ω, t => xor (S.enc t ω.1) (nz ω.2 0 t)
  | i + 1, ω, t => xor (S.relay i t (recv S i ω)) (nz ω.2 (i + 1) t)

/-- `sent S i ω t = X_{i,t}`, sent over link `i`. -/
def sent (S : Scheme m k T) : ℕ → Omega m k T → Fin T → Bool
  | 0, ω, t => S.enc t ω.1
  | i + 1, ω, t => S.relay i t (recv S i ω)

theorem recv_eq (S : Scheme m k T) (j : ℕ) (ω : Omega m k T) (t : Fin T) :
    recv S j ω t = xor (sent S j ω t) (nz ω.2 j t) := by
  cases j <;> rfl

theorem recv_congr (S : Scheme m k T) (j : ℕ) : ∀ ω ω' : Omega m k T, ω.1 = ω'.1 →
    (∀ j' ≤ j, ∀ s, nz ω.2 j' s = nz ω'.2 j' s) → recv S j ω = recv S j ω' := by
  induction j with
  | zero =>
    intro ω ω' h1 h2; funext t; simp only [recv]; rw [h1, h2 0 le_rfl t]
  | succ j ih =>
    intro ω ω' h1 h2; funext t; simp only [recv]
    rw [ih ω ω' h1 (fun j' hj' => h2 j' (Nat.le_succ_of_le hj')), h2 (j + 1) le_rfl t]

theorem sent_congr (S : Scheme m k T) (j : ℕ) (ω ω' : Omega m k T) (h1 : ω.1 = ω'.1)
    (h2 : ∀ j' < j, ∀ s, nz ω.2 j' s = nz ω'.2 j' s) : sent S j ω = sent S j ω' := by
  cases j with
  | zero => funext t; simp only [sent]; rw [h1]
  | succ j =>
    funext t; simp only [sent]
    rw [recv_congr S j ω ω' h1 (fun j' hj' => h2 j' (Nat.lt_succ_of_le hj'))]

/-- Node `j+1` cannot know anything about `M` before time `j` (0-indexed). -/
theorem recv_early (S : Scheme m k T) (j : ℕ) : ∀ ω ω' : Omega m k T, ω.2 = ω'.2 →
    ∀ s : Fin T, (s : ℕ) < j → recv S j ω s = recv S j ω' s := by
  induction j with
  | zero => intro ω ω' _ s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ j ih =>
    intro ω ω' h s hs
    simp only [recv]
    rw [h, S.causal j s (recv S j ω) (recv S j ω') (fun s' hs' => ih ω ω' h s' (by
      have := Fin.lt_iff_val_lt_val.mp hs'; omega))]

/-- The probability weight of `ω = (M, N)`: uniform `M`, i.i.d. `Bern(p)` noise. -/
noncomputable def wt (p : ℝ) (ω : Omega m k T) : ℝ := (1 / 2) ^ m * noiseW p ω.2

theorem wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Omega m k T) : 0 ≤ wt p ω :=
  mul_nonneg (by positivity) (noiseW_nonneg hp0 hp1 _)

theorem sum_msg (c : ℝ) : ∑ _M : Fin m → Bool, (1 / 2 : ℝ) ^ m * c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem sum_wt (p : ℝ) : ∑ ω : Omega m k T, wt p ω = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ M : Fin m → Bool, ∑ N : Noise k T, wt p (M, N) = (1 / 2 : ℝ) ^ m * 1 := by
    intro M
    simp only [wt]
    rw [← Finset.mul_sum, sum_noiseW]
  rw [Finset.sum_congr rfl fun M _ => h M]
  exact sum_msg 1

/-- The character `χ_A(M) = Π_{l ∈ A} (-1)^{M_l}`. -/
def chi (A : Finset (Fin m)) (M : Fin m → Bool) : ℝ :=
  ∏ l, if l ∈ A then (if M l then -1 else 1) else 1

theorem chi_sq (A : Finset (Fin m)) (M : Fin m → Bool) : chi A M ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun l _ => by split_ifs <;> norm_num

theorem sum_chi {A : Finset (Fin m)} (hA : A.Nonempty) : ∑ M : Fin m → Bool, chi A M = 0 := by
  unfold chi
  rw [sum_prod_bool (fun l b => if l ∈ A then (if b then -1 else 1) else 1)]
  obtain ⟨l0, hl0⟩ := hA
  refine Finset.prod_eq_zero (Finset.mem_univ l0) ?_
  simp [hl0]

theorem sum_wt_chi (p : ℝ) {A : Finset (Fin m)} (hA : A.Nonempty) :
    ∑ ω : Omega m k T, wt p ω * chi A ω.1 = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun N _ => ?_
  simp only [wt]
  have : ∑ M : Fin m → Bool, (1 / 2 : ℝ) ^ m * noiseW p N * chi A M =
      (1 / 2 : ℝ) ^ m * noiseW p N * ∑ M : Fin m → Bool, chi A M := by
    rw [Finset.mul_sum]
  rw [this, sum_chi hA, mul_zero]

theorem sum_wt_chi_sq (p : ℝ) (A : Finset (Fin m)) :
    ∑ ω : Omega m k T, wt p ω * chi A ω.1 ^ 2 = 1 := by
  simp only [chi_sq, mul_one]; exact sum_wt p

/-- `ψ_A(i+1, t) = Var(E[χ_A(M) | Y_{i+1,1}^t])`. -/
noncomputable def psiN (p : ℝ) (S : Scheme m k T) (A : Finset (Fin m)) (i t : ℕ) : ℝ :=
  cvar (wt p) (fun ω => chi A ω.1) (fun ω => mask t (recv S i ω))

theorem cvar_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin m)) {κ : Type*}
    [DecidableEq κ] (K : Omega m k T → κ) :
    cvar (wt p) (fun ω => chi A ω.1) K ≤ 1 := by
  have hw := wt_nonneg (m := m) (k := k) (T := T) hp0 hp1
  have h1 := cvar_mono hw (fun ω => chi A ω.1) K (fun ω => ω) K (fun ω => rfl)
  rw [cvar_of_measurable hw _ (fun ω => ω) (fun ω => chi A ω.1) (fun ω => rfl)] at h1
  rw [sum_wt_chi_sq] at h1
  nlinarith [sq_nonneg (∑ ω : Omega m k T, wt p ω * chi A ω.1)]

theorem cvar_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin m)) {κ : Type*}
    [DecidableEq κ] (K : Omega m k T → κ) :
    0 ≤ cvar (wt p) (fun ω => chi A ω.1) K :=
  cvar_nonneg (wt_nonneg hp0 hp1) (sum_wt p) _ K

/-- Before time `j+1` node `j+1` has no information: `ψ_A(j+1, t) = 0` for `t ≤ j`. -/
theorem psiN_early {p : ℝ} (S : Scheme m k T) {A : Finset (Fin m)} (hA : A.Nonempty) (j t : ℕ)
    (ht : t ≤ j) : psiN p S A j t = 0 := by
  set K : Omega m k T → Word T := fun ω => mask t (recv S j ω) with hKdef
  have hK : ∀ ω : Omega m k T, K ω = K (fun _ => false, ω.2) := by
    intro ω
    simp only [hKdef]
    funext s
    simp only [mask]
    split_ifs with hs
    · exact recv_early S j ω (fun _ => false, ω.2) rfl s (lt_of_lt_of_le hs ht)
    · rfl
  have hnum : ∀ c, fnum (wt p) (fun ω => chi A ω.1) K c = 0 := by
    intro c
    unfold fnum
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun N _ => ?_
    have : ∑ M : Fin m → Bool, (if K (M, N) = c then wt p (M, N) * chi A M else 0) =
        (if K (fun _ => false, N) = c then (1 / 2 : ℝ) ^ m * noiseW p N else 0) *
          ∑ M : Fin m → Bool, chi A M := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [hK (M, N)]
      split_ifs <;> simp [wt]
    rw [this, sum_chi hA, mul_zero]
  unfold psiN cvar cexp
  simp only [← hKdef, hnum, zero_div, sum_wt_chi p hA]
  simp

end InfoTheory.PaperProofs.InformationVelocityBscTandem
