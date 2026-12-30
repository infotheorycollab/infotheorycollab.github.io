import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.TandemStep
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Induction

/-!
# Theorem 1 (`B`-step causal martingale-variance converse)

Step 4 (Fourier expansion of the success probability) and the assembly of Steps 1–4.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset Filter Topology

variable {m k T : ℕ}

/-- `Pr[M̂ = M]` for the scheme `S` (node `k` decodes from `Y_{k,1}^T`). -/
noncomputable def succProb (p : ℝ) (S : Scheme m k T) : ℝ :=
  ∑ ω : Omega m k T, wt p ω * (if S.dec (recv S (k - 1) ω) = ω.1 then 1 else 0)

/-- Weighted Cauchy–Schwarz. -/
theorem wcs {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (a b : Ω → ℝ) :
    (∑ ω, w ω * a ω * b ω) ^ 2 ≤ (∑ ω, w ω * a ω ^ 2) * ∑ ω, w ω * b ω ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => Real.sqrt (w ω) * a ω)
    (fun ω => Real.sqrt (w ω) * b ω)
  have e1 : ∀ ω, Real.sqrt (w ω) * a ω * (Real.sqrt (w ω) * b ω) = w ω * a ω * b ω := by
    intro ω
    rw [show Real.sqrt (w ω) * a ω * (Real.sqrt (w ω) * b ω) =
      Real.sqrt (w ω) ^ 2 * a ω * b ω by ring, Real.sq_sqrt (hw ω)]
  have e2 : ∀ (c : Ω → ℝ) ω, (Real.sqrt (w ω) * c ω) ^ 2 = w ω * c ω ^ 2 := by
    intro c ω; rw [mul_pow, Real.sq_sqrt (hw ω)]
  simp only [e1, e2] at h
  exact h

theorem sign_mul_add (a b : Bool) :
    1 + (if a then (-1 : ℝ) else 1) * (if b then -1 else 1) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num

/-- `1{M' = M} = 2^{-m} Σ_A χ_A(M) χ_A(M')`. -/
theorem ind_eq_chi (M M' : Fin m → Bool) :
    (if M' = M then (1 : ℝ) else 0) =
      (1 / 2) ^ m * ∑ A : Finset (Fin m), chi A M * chi A M' := by
  have h1 : ∀ A : Finset (Fin m), chi A M * chi A M' =
      ∏ l ∈ A, ((if M l then (-1 : ℝ) else 1) * (if M' l then -1 else 1)) := by
    intro A
    unfold chi
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun l _ => (by split_ifs <;> ring :
      ((if l ∈ A then (if M l then (-1 : ℝ) else 1) else 1) *
        (if l ∈ A then (if M' l then (-1 : ℝ) else 1) else 1)) =
      if l ∈ A then (if M l then (-1 : ℝ) else 1) * (if M' l then (-1 : ℝ) else 1) else 1))]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  simp only [sign_mul_add]
  by_cases h : M = M'
  · subst h
    simp only [if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow]; norm_num
  · rw [if_neg (Ne.symm h)]
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl), mul_zero]

/-- **Step 4**: `Pr[M̂ = M] ≤ 2^{-m} + (1 - 2^{-m}) max_{A ≠ ∅} √ψ_A(k, T)`. -/
theorem succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Scheme m k T) {bnd : ℝ}
    (hbnd : ∀ A : Finset (Fin m), A.Nonempty → psiN p S A (k - 1) T ≤ bnd) :
    succProb p S ≤ (1 / 2) ^ m + (1 - (1 / 2) ^ m) * Real.sqrt bnd := by
  have hw := wt_nonneg (m := m) (k := k) (T := T) hp0 hp1
  set E : Finset (Fin m) → ℝ := fun A =>
    ∑ ω : Omega m k T, wt p ω * chi A ω.1 * chi A (S.dec (recv S (k - 1) ω)) with hEdef
  have hsucc : succProb p S = (1 / 2) ^ m * ∑ A : Finset (Fin m), E A := by
    unfold succProb
    simp only [ind_eq_chi, hEdef]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun ω _ => by ring
  have hE0 : E ∅ = 1 := by
    simp only [hEdef, chi, Finset.notMem_empty, if_false, Finset.prod_const_one, mul_one]
    exact sum_wt p
  have hEA : ∀ A : Finset (Fin m), A.Nonempty → E A ≤ Real.sqrt bnd := by
    intro A hA
    set K : Omega m k T → Word T := fun ω => mask T (recv S (k - 1) ω) with hK
    have hV : ∀ ω : Omega m k T, chi A (S.dec (recv S (k - 1) ω)) =
        (fun u : Word T => chi A (S.dec u)) (K ω) := fun ω => by simp only [hK, mask_full]
    have h1 : E A = ∑ ω : Omega m k T, wt p ω * chi A (S.dec (recv S (k - 1) ω)) *
        cexp (wt p) (fun ω => chi A ω.1) K ω := by
      simp only [hEdef]
      rw [sum_meas_cexp hw (fun ω => chi A ω.1) K (fun ω => chi A (S.dec (recv S (k - 1) ω)))
        (fun u : Word T => chi A (S.dec u)) hV]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have h2 := wcs hw (fun ω => chi A (S.dec (recv S (k - 1) ω)))
      (fun ω => cexp (wt p) (fun ω => chi A ω.1) K ω)
    have h3 : ∑ ω : Omega m k T, wt p ω * chi A (S.dec (recv S (k - 1) ω)) ^ 2 = 1 := by
      simp only [chi_sq, mul_one]; exact sum_wt p
    have h4 : ∑ ω : Omega m k T, wt p ω * cexp (wt p) (fun ω => chi A ω.1) K ω ^ 2 =
        psiN p S A (k - 1) T := by
      unfold psiN cvar
      rw [← hK, sum_wt_chi p hA]
      ring
    beta_reduce at h2
    rw [h3, h4, one_mul, ← h1] at h2
    exact (le_abs_self _).trans ((Real.abs_le_sqrt h2).trans (Real.sqrt_le_sqrt (hbnd A hA)))
  have hcard : ((Finset.univ.erase (∅ : Finset (Fin m))).card : ℝ) = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast; ring
  rw [hsucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m))), hE0]
  have hsum : ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin m)), E A ≤
      ∑ _A ∈ Finset.univ.erase (∅ : Finset (Fin m)), Real.sqrt bnd :=
    Finset.sum_le_sum fun A hA =>
      hEA A (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA))
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hm : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  have e : (1 / 2 : ℝ) ^ m * ((2 ^ m - 1) * Real.sqrt bnd) = (1 - (1 / 2) ^ m) * Real.sqrt bnd := by
    linear_combination (Real.sqrt bnd) * hm
  have := mul_le_mul_of_nonneg_left hsum hpos
  rw [e] at this
  linarith

/-! ### Assembly -/

theorem βx_succ_le {B : ℕ} {β : Fin B → ℝ} (hanti : Antitone β) (j : ℕ) (hj : j + 1 < B) :
    βx β (j + 1) ≤ βx β j := by
  simp only [βx, dif_pos hj, dif_pos (by omega : j < B)]
  exact hanti (Fin.mk_le_mk.mpr (Nat.le_succ j))

theorem vB_eq {B : ℕ} (hB : 1 ≤ B) (β : Fin B → ℝ) :
    vB β = βx β 0 / ((B : ℝ) - (∑ j ∈ range B, βx β j - βx β 0)) := by
  have hnum : ∑ j : Fin B, (if (j : ℕ) = 0 then β j else 0) = βx β 0 := by
    rw [show (∑ j : Fin B, (if (j : ℕ) = 0 then β j else 0)) =
      ∑ j : Fin B, (fun n : ℕ => if n = 0 then βx β n else 0) (j : ℕ) from
      Finset.sum_congr rfl fun j _ => by simp only [βx, dif_pos j.isLt]]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n = 0 then βx β n else 0) B,
      Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hden : ∑ j : Fin B, (if (j : ℕ) = 0 then 0 else β j) = ∑ j ∈ range B, βx β j - βx β 0 := by
    have : ∀ j : Fin B, (if (j : ℕ) = 0 then 0 else β j) =
        βx β j - (if (j : ℕ) = 0 then β j else 0) := fun j => by
      simp only [βx, dif_pos j.isLt]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, hnum,
      Fin.sum_univ_eq_sum_range (βx β) B]
  unfold vB
  rw [hnum, hden]

/-- `Ψ(i, t) = ψ(i, t)` with `ψ(0, ·) = 1`, as used in the exponential induction. -/
theorem psi_bound {B : ℕ} (hB : 1 ≤ B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ}
    (hβpos : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1) (hanti : Antitone β) (hD : DualOp p β)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hΦ : (1 - βx β 0) * Real.exp (-((B : ℝ) * mu)) +
      ∑ j ∈ range B, (βx β j - βx β (j + 1)) * Real.exp (lam - ((B : ℝ) - j) * mu) ≤ 1)
    (S : Scheme m k T) {A : Finset (Fin m)} (hA : A.Nonempty) (hk : 1 ≤ k) :
    psiN p S A (k - 1) T ≤ Real.exp (((B : ℝ) - 1) * lam - lam * k + mu * T) := by
  have hb0 : 0 ≤ 1 - βx β 0 := by
    simp only [βx, dif_pos (by omega : 0 < B)]; linarith [hβ1 ⟨0, by omega⟩]
  have hβB : βx β B = 0 := by simp [βx]
  have hα : ∀ j ∈ range B, 0 ≤ βx β j - βx β (j + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hjB : j + 1 < B
    · linarith [βx_succ_le hanti j hjB]
    · have : j + 1 = B := by omega
      rw [this, hβB]
      simp only [βx, dif_pos hj', sub_zero]
      exact (hβpos _).le
  have hind := exp_induction (T := T) (K := k) hB (βx β) (prevN p S A) hlam hmu
    (fun t => le_refl _)
    (fun i t => by
      cases i with
      | zero => exact le_refl _
      | succ i' => exact cvar_le_one hp0.le hp1.le A _)
    (fun i t hi hti => by
      cases i with
      | zero => omega
      | succ i' => exact le_of_eq (psiN_early S hA i' t (by omega)))
    (fun i t hi hik htB => by
      cases i with
      | zero => omega
      | succ i' =>
        exact tandem_rec S A (by omega) (by omega) htB hp0 hp1 hβpos
          (fun j hj => βx_succ_le hanti j hj) hD)
    hb0 hα hΦ T le_rfl k le_rfl
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact hind

/-- **Theorem 1** (`B`-step causal martingale-variance converse). If `1 ≥ β_1 ≥ … ≥ β_B > 0`
satisfy (dual-op), then for every `v > v_B` there are `C, c > 0` such that every deterministic
`k`-hop scheme for `m`-bit messages with horizon `T ≤ ⌈k / v⌉` has
`Pr[M̂ = M] ≤ 2^{-m} + (1 - 2^{-m}) C e^{-ck}`. -/
theorem b_step_converse {B : ℕ} (hB : 1 ≤ B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {β : Fin B → ℝ} (hβpos : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1) (hanti : Antitone β)
    (hD : DualOp p β) {v : ℝ} (hv : vB β < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m k T : ℕ) (S : Scheme m k T), 1 ≤ k →
      T ≤ ⌈(k : ℝ) / v⌉₊ →
        succProb p S ≤ (1 / 2) ^ m + (1 - (1 / 2) ^ m) * (C * Real.exp (-(c * k))) := by
  have hp1' : p < 1 := by linarith
  set b := βx β with hbdef
  have hb0' : b 0 = β ⟨0, by omega⟩ := by simp [hbdef, βx, (by omega : 0 < B)]
  have hb0 : 0 ≤ 1 - b 0 := by rw [hb0']; linarith [hβ1 ⟨0, by omega⟩]
  have hb0pos : 0 < b 0 := by rw [hb0']; exact hβpos _
  have hβB : b B = 0 := by simp [hbdef, βx]
  have hα : ∀ j ∈ range B, 0 ≤ b j - b (j + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hjB : j + 1 < B
    · linarith [βx_succ_le hanti j hjB]
    · have : j + 1 = B := by omega
      rw [this, hβB]
      simp only [hbdef, βx, dif_pos hj', sub_zero]
      exact (hβpos _).le
  -- the denominator `B - Σ_{j ≥ 2} β_j ≥ 1`
  have hsumle : ∑ j ∈ range B, b j - b 0 ≤ (B : ℝ) - 1 := by
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∑ j ∈ range B', b (j + 1) ≤ ∑ _j ∈ range B', (1 : ℝ) :=
      Finset.sum_le_sum fun j hj => by
        simp only [hbdef, βx, dif_pos (by have := Finset.mem_range.mp hj; omega : j + 1 < B' + 1)]
        exact hβ1 _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    push_cast
    linarith
  set D := (B : ℝ) - (∑ j ∈ range B, b j - b 0) with hD'
  have hD1 : 1 ≤ D := by rw [hD']; linarith
  have hvB : vB β = b 0 / D := by rw [vB_eq hB β]
  have hvBpos : 0 < vB β := by rw [hvB]; exact div_pos hb0pos (by linarith)
  set v0 := (vB β + v) / 2 with hv0
  have hv0a : vB β < v0 := by rw [hv0]; linarith
  have hv0b : v0 < v := by rw [hv0]; linarith
  have hv0pos : 0 < v0 := by linarith
  have hvpos : 0 < v := by linarith
  have hL : b 0 < v0 * D := by
    rw [hvB, div_lt_iff₀ (by linarith)] at hv0a; linarith
  obtain ⟨lam, hlam, hΦ⟩ := exists_lam b hβB hb0 hα hv0pos hL
  have hc : 0 < lam * (1 - v0 / v) / 2 := by
    have : v0 / v < 1 := (div_lt_one hvpos).mpr hv0b
    have : 0 < 1 - v0 / v := by linarith
    positivity
  refine ⟨Real.exp (((B : ℝ) - 1 + v0) * lam / 2), lam * (1 - v0 / v) / 2, Real.exp_pos _, hc, ?_⟩
  intro m k T S hk hT
  have hTk : (T : ℝ) ≤ (k : ℝ) / v + 1 := by
    have h1 : (T : ℝ) ≤ (⌈(k : ℝ) / v⌉₊ : ℝ) := by exact_mod_cast hT
    have h2 := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg k) hvpos.le)
    linarith
  set X := ((B : ℝ) - 1 + v0) * lam - lam * (1 - v0 / v) * k with hX
  have hbnd : ∀ A : Finset (Fin m), A.Nonempty → psiN p S A (k - 1) T ≤ Real.exp X := by
    intro A hA
    refine (psi_bound hB hp0 hp1' hβpos hβ1 hanti hD hlam.le (by positivity) hΦ S hA hk).trans ?_
    apply Real.exp_le_exp.mpr
    rw [hX]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : v0 * lam * (k / v) = lam * (v0 / v) * k := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have := mul_le_mul_of_nonneg_left hTk (by positivity : (0 : ℝ) ≤ v0 * lam)
    rw [mul_add, e, mul_one] at this
    nlinarith
  have hs := succ_le hp0.le hp1'.le S hbnd
  have hsq : Real.sqrt (Real.exp X) =
      Real.exp (((B : ℝ) - 1 + v0) * lam / 2) * Real.exp (-(lam * (1 - v0 / v) / 2 * k)) := by
    rw [← Real.exp_add, show X = (((B : ℝ) - 1 + v0) * lam / 2 + -(lam * (1 - v0 / v) / 2 * k)) +
      (((B : ℝ) - 1 + v0) * lam / 2 + -(lam * (1 - v0 / v) / 2 * k)) by rw [hX]; ring,
      Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hsq] at hs
  linarith [hs]

/-- The information velocity in the sense of Definition 1: `v` is achievable for `m`-bit
messages if there are `k`-hop schemes with horizons `T(k) ≤ ⌈k / v⌉` whose error probability
tends to `0`. -/
def Achievable (p : ℝ) (m : ℕ) (v : ℝ) : Prop :=
  ∃ (Tf : ℕ → ℕ) (S : ∀ k, Scheme m k (Tf k)), (∀ k, Tf k ≤ ⌈(k : ℝ) / v⌉₊) ∧
    Tendsto (fun k => 1 - succProb p (S k)) atTop (𝓝 0)

/-- **Theorem 1**, consequence: every achievable velocity is at most `v_B`, i.e.
`v_m(BSC(p)) ≤ v_B` for every `m ≥ 1`. -/
theorem velocity_le {B : ℕ} (hB : 1 ≤ B) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {β : Fin B → ℝ} (hβpos : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1) (hanti : Antitone β)
    (hD : DualOp p β) {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hach : Achievable p m v) : v ≤ vB β := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨C, c, hC, hc, hconv⟩ := b_step_converse hB hp0 hp1 hβpos hβ1 hanti hD hcon
  obtain ⟨Tf, S, hT, hlim⟩ := hach
  have hm2 : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 2 := by norm_num
  set ε := (1 - (1 / 2 : ℝ) ^ m) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hεpos
  set k := max N (max 1 (⌈2 * C / c⌉₊ + 1)) with hkdef
  have hkN : N ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkC : (2 * C / c : ℝ) ≤ k := by
    have h1 : ⌈2 * C / c⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 := Nat.le_ceil (2 * C / c)
    have h3 : ((⌈2 * C / c⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hexp : C * Real.exp (-(c * k)) ≤ 1 / 2 := by
    have h1 : 1 + c * k ≤ Real.exp (c * k) := by
      have := Real.add_one_le_exp (c * k); linarith
    have h2 : Real.exp (-(c * k)) * Real.exp (c * k) = 1 := by
      rw [← Real.exp_add]; simp
    have hck : 2 * C ≤ c * k := by
      rw [div_le_iff₀ hc] at hkC; linarith
    have h3 : 0 < Real.exp (-(c * k)) := Real.exp_pos _
    nlinarith
  have hs := hconv m k (Tf k) (S k) hk1 (hT k)
  have hd := hN k hkN
  rw [Real.dist_eq, sub_zero] at hd
  have hd' := (abs_lt.mp hd).2
  have hpos : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hexp hpos]

end InfoTheory.PaperProofs.InformationVelocityBscTandem
