import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Small
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Branch

/-!
# Large offsets: uniform positivity of the omitted entries (Section IV)
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

/-- Normalized intersection entry: `a_s = C(w,s) R_s Φ_I`. -/
noncomputable def PhiI (n w k s : ℕ) : ℝ :=
  xc n w k * altP (k - 1 - s) (phiI n w s) -
    (-1 : ℝ) ^ (k - 1 - s) * (Dr w k / ((n : ℝ) - k + 1)) * Tp (phiI n w s) (k - 1 - s) *
      (Dr w k / ((w : ℝ) - s) - yc n w k * Lc n w k)

/-- Normalized Hahn transform: `B_j = c_{jj} C(w,j) Φ_H`. -/
noncomputable def PhiH (n w k j : ℕ) : ℝ :=
  ∑ i ∈ range (j - k + 1), (-1 : ℝ) ^ i * Tp (phiH n w j) i * (1 - xc n w k * Rr n w k (j - i)) +
    (-1 : ℝ) ^ (j - k + 1) * Tp (phiH n w j) (j - k + 1) * (yc n w k * Lc n w k)

/-- The perturbation size `δ = (2w+1)/(n-2w) + w²/(n-2w)²`. -/
noncomputable def dl (n w : ℕ) : ℝ :=
  (2 * (w : ℝ) + 1) / ((n : ℝ) - 2 * w) + (w : ℝ) ^ 2 / ((n : ℝ) - 2 * w) ^ 2

lemma frac_close {A A0 B B0 α β e1 e2 : ℝ} (hβ : 0 < β) (hB : β ≤ B) (hB0 : β ≤ B0)
    (hA : |A - A0| ≤ e1) (hBB : |B - B0| ≤ e2) (hA0 : 0 ≤ A0) (hA0α : A0 ≤ α) :
    |A / B - A0 / B0| ≤ e1 / β + α * e2 / β ^ 2 := by
  have hBp : 0 < B := lt_of_lt_of_le hβ hB
  have hB0p : 0 < B0 := lt_of_lt_of_le hβ hB0
  have e : A / B - A0 / B0 = (A - A0) / B + A0 * (B0 - B) / (B * B0) := by
    field_simp; ring
  rw [e]
  have he1 : 0 ≤ e1 := le_trans (abs_nonneg _) hA
  have he2 : 0 ≤ e2 := le_trans (abs_nonneg _) hBB
  have hα : 0 ≤ α := le_trans hA0 hA0α
  have h1 : |(A - A0) / B| ≤ e1 / β := by
    rw [abs_div, abs_of_pos hBp]
    exact div_le_div₀ he1 hA hβ hB
  have h2 : |A0 * (B0 - B) / (B * B0)| ≤ α * e2 / β ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hA0, abs_of_pos (mul_pos hBp hB0p), abs_sub_comm]
    apply div_le_div₀ (mul_nonneg hα he2) (mul_le_mul hA0α hBB (abs_nonneg _) hα) (by positivity)
    rw [sq]; exact mul_le_mul hB hB0 hβ.le hBp.le
  calc _ ≤ |(A - A0) / B| + |A0 * (B0 - B) / (B * B0)| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

lemma Tp_bounds {φ : ℕ → ℝ} {F : ℝ} {i : ℕ} (h : ∀ q, q < i → 0 ≤ φ q ∧ φ q ≤ F) :
    0 ≤ Tp φ i ∧ Tp φ i ≤ F ^ i / (i.factorial : ℝ) := by
  unfold Tp
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have h0 : 0 ≤ ∏ q ∈ range i, φ q :=
    Finset.prod_nonneg (fun q hq => (h q (mem_range.1 hq)).1)
  have h1 : ∏ q ∈ range i, φ q ≤ F ^ i := by
    calc ∏ q ∈ range i, φ q ≤ ∏ q ∈ range i, F :=
          Finset.prod_le_prod₀ (fun q hq => (h q (mem_range.1 hq)).1)
            (fun q hq => (h q (mem_range.1 hq)).2)
      _ = F ^ i := by simp
  exact ⟨div_nonneg h0 hf.le, div_le_div_of_nonneg_right h1 hf.le⟩

lemma Tp_sum_le {φ : ℕ → ℝ} {F : ℝ} (hF : 0 ≤ F) {l : ℕ}
    (h : ∀ q, q < l → 0 ≤ φ q ∧ φ q ≤ F) : ∑ i ∈ range l, Tp φ i ≤ Real.exp F := by
  calc ∑ i ∈ range l, Tp φ i ≤ ∑ i ∈ range l, F ^ i / (i.factorial : ℝ) := by
        apply Finset.sum_le_sum; intro i hi
        exact (Tp_bounds (fun q hq => h q (by simp at hi; omega))).2
    _ ≤ Real.exp F := Real.sum_le_exp_of_nonneg hF l

section
variable {n w k : ℕ}

lemma entryI' (hs : Std n w k) {s : ℕ} (hsk : s < k) :
    aP n w k (pstar n w k) s = ch w s * Rr n w k s * PhiI n w k s := entryI hs hsk

lemma entryH' (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k) {j : ℕ}
    (hkj : k < j) (hjw : j ≤ w) :
    Bt n w (aP n w k (pstar n w k)) j = cc n w j j * ch w j * PhiH n w k j := entryH hI hH hs hkj hjw

/-- Factor bounds on the intersection side. -/
lemma phiI_bounds (hβ : 0 < (n : ℝ) - 2 * w) {s q : ℕ} (hsq : s + q < w) :
    (0 ≤ phiI n w s q ∧ phiI n w s q ≤ (w : ℝ) ^ 2 / ((n : ℝ) - 2 * w)) ∧
      |phiI n w s q - phiI n w s 0| ≤ dl n w * ((q : ℝ) + 1) := by
  have hsq' : (s : ℝ) + q < w := by exact_mod_cast hsq
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hB : (n : ℝ) - 2 * w ≤ (n : ℝ) - s - q := by linarith
  have hB0 : (n : ℝ) - 2 * w ≤ (n : ℝ) - s := by linarith
  have hBp : 0 < (n : ℝ) - s - q := by linarith
  unfold phiI
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · apply div_le_div₀ (by positivity) _ hβ hB
    have : 0 ≤ (w : ℝ) - s - q := by linarith
    nlinarith
  · have h := frac_close (A := ((w : ℝ) - s - q) ^ 2) (A0 := ((w : ℝ) - s - (0 : ℕ)) ^ 2)
      (B := (n : ℝ) - s - q) (B0 := (n : ℝ) - s - (0 : ℕ)) (α := (w : ℝ) ^ 2)
      (e1 := (2 * (w : ℝ) + 1) * q) (e2 := q) hβ hB (by simpa using hB0) ?_ ?_ (by positivity) ?_
    · calc _ ≤ _ := h
        _ = dl n w * q := by unfold dl; ring
        _ ≤ dl n w * ((q : ℝ) + 1) := by
          have : 0 ≤ dl n w := by unfold dl; positivity
          nlinarith
    · simp only [Nat.cast_zero, sub_zero]
      rw [abs_le]; constructor <;> nlinarith
    · simp only [Nat.cast_zero, sub_zero]
      rw [abs_le]; constructor <;> linarith
    · simp only [Nat.cast_zero, sub_zero]
      have : 0 ≤ (w : ℝ) - s := by linarith
      nlinarith

/-- Factor bounds on the Hahn side. -/
lemma phiH_bounds (hβ : 0 < (n : ℝ) - 2 * w) (hw1 : 1 ≤ w) {j q : ℕ} (hjw : j ≤ w) (hqj : q ≤ j) :
    (0 ≤ phiH n w j q ∧ phiH n w j q ≤ (w : ℝ) ^ 2 / ((n : ℝ) - 2 * w)) ∧
      |phiH n w j q - phiH n w j 0| ≤ dl n w * ((q : ℝ) + 1) := by
  have hjw' : (j : ℝ) ≤ w := by exact_mod_cast hjw
  have hqj' : (q : ℝ) ≤ j := by exact_mod_cast hqj
  have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hB : (n : ℝ) - 2 * w ≤ (n : ℝ) + 2 - 2 * j + q := by linarith
  have hB0 : (n : ℝ) - 2 * w ≤ (n : ℝ) + 2 - 2 * j + (0 : ℕ) := by push_cast; linarith
  unfold phiH
  have hA0 : 0 ≤ ((j : ℝ) - q) * ((w : ℝ) - j + q + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hAw : ((j : ℝ) - q) * ((w : ℝ) - j + q + 1) ≤ (w : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((j : ℝ) - q - ((w : ℝ) - j + q + 1))]
  refine ⟨⟨div_nonneg hA0 (by linarith), div_le_div₀ (by positivity) hAw hβ hB⟩, ?_⟩
  have hA00 : 0 ≤ ((j : ℝ) - (0 : ℕ)) * ((w : ℝ) - j + (0 : ℕ) + 1) := by
    push_cast; exact mul_nonneg (by linarith) (by linarith)
  have hA0w : ((j : ℝ) - (0 : ℕ)) * ((w : ℝ) - j + (0 : ℕ) + 1) ≤ (w : ℝ) ^ 2 := by
    push_cast; nlinarith [sq_nonneg ((j : ℝ) - ((w : ℝ) - j + 1))]
  have h := frac_close (A := ((j : ℝ) - q) * ((w : ℝ) - j + q + 1))
    (A0 := ((j : ℝ) - (0 : ℕ)) * ((w : ℝ) - j + (0 : ℕ) + 1))
    (B := (n : ℝ) + 2 - 2 * j + q) (B0 := (n : ℝ) + 2 - 2 * j + (0 : ℕ)) (α := (w : ℝ) ^ 2)
    (e1 := (2 * (w : ℝ) + 1) * q) (e2 := q) hβ hB hB0 ?_ ?_ hA00 hA0w
  · calc _ ≤ _ := h
      _ = dl n w * q := by unfold dl; ring
      _ ≤ dl n w * ((q : ℝ) + 1) := by
        have : 0 ≤ dl n w := by unfold dl; positivity
        nlinarith
  · push_cast
    rw [abs_le]; constructor <;> nlinarith
  · push_cast
    rw [abs_le]; constructor <;> linarith

lemma Rr_le_k1 (hs : Std n w k) : ∀ r, k + 1 ≤ r → r ≤ w →
    0 ≤ Rr n w k r ∧ Rr n w k r ≤ Rr n w k (k + 1) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro h1 h2
    have hpos := Rr_pos (n := n) (w := w) (k := k) (by have := hs.hn; omega)
      (by have := hs.hkw; omega) h2
    refine ⟨hpos.le, ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · rw [he]
    · obtain ⟨-, ih2⟩ := ih (by omega) (by omega)
      have hR := Rr_succ (n := n) (w := w) (k := k) (by have := hs.hn; omega) (r := r) (by omega)
      have hr0 := Rr_pos (n := n) (w := w) (k := k) (by have := hs.hn; omega)
        (by have := hs.hkw; omega) (show r ≤ w by omega)
      have hrn : (r : ℝ) < n := by exact_mod_cast (show r < n by have := hs.hn; omega)
      have hwn : (w : ℝ) ≤ n := by exact_mod_cast (show w ≤ n by have := hs.hn; omega)
      have : Rr n w k (r + 1) ≤ Rr n w k r := by
        have hnr : 0 < (n : ℝ) - r := by linarith
        rw [← mul_le_mul_iff_of_pos_right hnr, hR]
        exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
      linarith

lemma Rr_k1 (hs : Std n w k) : Rr n w k (k + 1) = ((w : ℝ) - k) / ((n : ℝ) - k) := by
  have hR := Rr_succ (n := n) (w := w) (k := k) (by have := hs.hn; omega) (r := k)
    (by have := hs.hkw; omega)
  rw [Rr_self (by have := hs.hkw; omega) (by have := hs.hn; omega)] at hR
  have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by have := hs.hn; have := hs.hkw; omega)
  rw [eq_div_iff (by linarith)]; linarith

lemma Lc_nonneg (hs : Std n w k) : 0 ≤ Lc n w k := by
  unfold Lc; have := hs.Q_ge; have := hs.D_ge; have := hs.k_ge; positivity

end

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

lemma wbeta_lim : Tendsto (fun m => (w m : ℝ) ^ 2 / ((n m : ℝ) - 2 * w m)) atTop (𝓝 (1 / c)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div (R.hn.sub (R.inv_w.const_mul 2))
    (by rw [mul_zero, sub_zero]; exact R.hc.ne')
  rw [mul_zero, sub_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  have : (n m : ℝ) / (w m : ℝ) ^ 2 - 2 * (1 / (w m : ℝ)) = ((n m : ℝ) - 2 * w m) / (w m : ℝ) ^ 2 := by
    field_simp
  simp only [Pi.div_apply]
  rw [this, one_div_div]

lemma beta_pos : ∀ᶠ m in atTop, 0 < (n m : ℝ) - 2 * w m := by
  filter_upwards [R.wbeta_lim.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / c by
    have := R.hc; positivity)), R.w_pos] with m h1 h2
  by_contra hcon; push_neg at hcon
  have : (w m : ℝ) ^ 2 / ((n m : ℝ) - 2 * w m) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) hcon
  linarith

lemma dl_lim : Tendsto (fun m => dl (n m) (w m)) atTop (𝓝 0) := by
  have h1 := R.wbeta_lim.mul ((R.inv_w.const_mul 2).add (R.inv_w.pow 2))
  have h2 := (R.wbeta_lim.pow 2).mul (R.inv_w.pow 2)
  have h := h1.add h2
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.beta_pos] with m hm hb
  unfold dl
  field_simp

lemma Rk1_lim : Tendsto (fun m => Rr (n m) (w m) (k m) (k m + 1)) atTop (𝓝 0) := by
  have hup : Tendsto (fun m => (w m : ℝ) ^ 2 / ((n m : ℝ) - 2 * w m) * (1 / (w m : ℝ))) atTop
      (𝓝 0) := by simpa using R.wbeta_lim.mul R.inv_w
  apply squeeze_zero' _ _ hup
  · filter_upwards [R.std] with m hs
    exact (Rr_pos (by have := hs.hn; omega) (by have := hs.hkw; omega)
      (by have := hs.hkw; omega)).le
  · filter_upwards [R.std, R.w_pos, R.beta_pos] with m hs hm hb
    rw [Rr_k1 hs]
    have hkw : (k m : ℝ) ≤ w m := by exact_mod_cast (show k m ≤ w m by have := hs.hkw; omega)
    have hk0 : (0 : ℝ) ≤ k m := by positivity
    rw [show (w m : ℝ) ^ 2 / ((n m : ℝ) - 2 * w m) * (1 / (w m : ℝ)) =
      (w m : ℝ) / ((n m : ℝ) - 2 * w m) by field_simp]
    apply div_le_div₀ hm.le (by linarith) hb (by linarith)

lemma wrho_lim : Tendsto (fun m => (w m : ℝ) * (Dr (w m) (k m) / ((n m : ℝ) - k m + 1))) atTop
    (𝓝 ((1 - t) / c)) := by
  have h := R.d_lim.div (R.q_lim.add ((R.hk.mul R.inv_w).add (R.inv_w.pow 2))) (by
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact R.hc.ne')
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  simp only [Pi.div_apply]
  have hQ := hs.Q_ge
  have : (n m : ℝ) - k m + 1 = Qr (n m) (k m) + k m + 1 := by unfold Qr; ring
  rw [this]
  have : 0 < Qr (n m) (k m) + k m + 1 := by have : (0 : ℝ) ≤ k m := by positivity
                                            linarith
  field_simp
  ring

lemma rho_lim : Tendsto (fun m => Dr (w m) (k m) / ((n m : ℝ) - k m + 1)) atTop (𝓝 0) := by
  have h := R.wrho_lim.mul R.inv_w
  rw [mul_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  field_simp

lemma rhoA_lim : Tendsto (fun m => Dr (w m) (k m) / ((n m : ℝ) - k m + 1) * Ac (n m) (w m) (k m) (k m))
    atTop (𝓝 ((1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2))) := by
  have h := R.wrho_lim.mul R.Ak_lim
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  field_simp

/-- Eventual uniform data. -/
lemma ev_unif (hξ : xi t c < 2) {F Lmax Cρ ε1 ε2 : ℝ} (hF : 1 / c < F) (hL : 1 / xi t c < Lmax)
    (hC : |(1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2)| < Cρ) (hε1 : 0 < ε1)
    (hε2 : 0 < ε2) :
    ∀ᶠ m in atTop, Std (n m) (w m) (k m) ∧ BranchOK (n m) (w m) (k m) ∧
      min (S0 t c) 1 / 2 ≤ Sc (n m) (w m) (k m) ∧
      min (S0 t c) 1 / 2 ≤ 1 - mc (n m) (w m) (k m) * fc (n m) (w m) (k m) ∧
      0 < (n m : ℝ) - 2 * w m ∧ (w m : ℝ) ^ 2 / ((n m : ℝ) - 2 * w m) ≤ F ∧
      dl (n m) (w m) ≤ ε1 ∧ Rr (n m) (w m) (k m) (k m + 1) ≤ ε2 ∧
      Lc (n m) (w m) (k m) ≤ Lmax ∧
      Dr (w m) (k m) / ((n m : ℝ) - k m + 1) ≤ 1 ∧
      Dr (w m) (k m) / ((n m : ℝ) - k m + 1) * Ac (n m) (w m) (k m) (k m) ≤ Cρ := by
  have hS0 := R.S0_pos
  have hC' : (1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2) < Cρ := lt_of_le_of_lt (le_abs_self _) hC
  filter_upwards [R.std, R.ev_branchOK hξ, R.ev_basic hξ, R.beta_pos,
    R.wbeta_lim.eventually (gt_mem_nhds hF), R.dl_lim.eventually (gt_mem_nhds hε1),
    R.Rk1_lim.eventually (gt_mem_nhds hε2), R.L_lim.eventually (gt_mem_nhds hL),
    R.rho_lim.eventually (gt_mem_nhds one_pos), R.rhoA_lim.eventually (gt_mem_nhds hC')]
    with m hs hb hbas hβ hwb hdl hRk hLm hρ hρA
  obtain ⟨-, -, -, -, -, h6, h7⟩ := hbas
  have hσ : min (S0 t c) 1 / 2 ≤ S0 t c / 2 := by
    have := min_le_left (S0 t c) 1; linarith
  refine ⟨hs, hb, by linarith, by linarith, hβ, hwb.le, hdl.le, hRk.le, ?_, hρ.le, hρA.le⟩
  unfold Lc; exact hLm.le

/-- Uniform positivity of `Φ_I` at large offsets. -/
theorem unifI (hξ : xi t c < 2) : ∃ P : ℕ, ∀ᶠ m in atTop, ∀ s, s < k m → P ≤ k m - 1 - s →
    0 < PhiI (n m) (w m) (k m) s := by
  have hc := R.hc
  set F : ℝ := 1 / c + 1 with hFdef
  have hF0 : 0 ≤ F := by positivity
  set Lmax : ℝ := 1 / xi t c + 1
  set Cρ : ℝ := |(1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2)| + 1
  set σ : ℝ := min (S0 t c) 1 / 2 with hσdef
  have hσ0 : 0 < σ := by have := R.S0_pos; rw [hσdef]; apply div_pos (lt_min this one_pos) two_pos
  have hσ1 : σ ≤ 1 := by
    rw [hσdef]; have := min_le_right (S0 t c) 1; linarith
  have hxi := R.xi_pos
  have hLmax : 0 < Lmax := by positivity
  have hCρ : 0 < Cρ := by positivity
  set E : ℝ := Real.exp (-F)
  have hE : 0 < E := Real.exp_pos _
  set ε : ℝ := σ * E / (4 * Cρ * (1 + Lmax))
  have hε : 0 < ε := by positivity
  obtain ⟨P0, hP0⟩ := altP_lower F hF0
  obtain ⟨P1, hP1⟩ := (Filter.eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) F).eventually (gt_mem_nhds hε)))
  refine ⟨max P0 P1, ?_⟩
  have hε1 : 0 < E / (8 * Real.exp (4 * max F 1)) := by positivity
  filter_upwards [R.ev_unif hξ (show 1 / c < F by linarith) (show 1 / xi t c < Lmax by linarith)
    (show _ < Cρ by linarith) hε1 one_pos] with m hm s hsk hP
  obtain ⟨hs, hb, hS, hmf, hβ, hwb, hdl, -, hLm, hρ1, hρA⟩ := hm
  set N := n m; set W := w m; set K := k m
  set p := K - 1 - s with hp
  have hW1 : s + p < W := by have := hs.hkw; omega
  have hφ : ∀ q, q < p → 0 ≤ phiI N W s q ∧ phiI N W s q ≤ F := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, -⟩ := phiI_bounds hβ (s := s) (q := q) (by omega)
    exact ⟨h1, h2.trans hwb⟩
  have hu := (phiI_bounds hβ (s := s) (q := 0) (by omega)).1
  have hcl : ∀ q, q < p → |phiI N W s q - phiI N W s 0| ≤ dl N W * ((q : ℝ) + 1) :=
    fun q hq => (phiI_bounds hβ (s := s) (q := q) (by omega)).2
  have hdl0 : 0 ≤ dl N W := by unfold dl; positivity
  have halt := hP0 p (le_of_max_le_left hP) (phiI N W s 0) (dl N W) (phiI N W s) hu.1
    (hu.2.trans hwb) hdl0 hφ hcl
  have hdlE : dl N W * Real.exp (4 * max F 1) ≤ E / 8 := by
    have h := mul_le_mul_of_nonneg_right hdl (Real.exp_pos (4 * max F 1)).le
    have e : E / (8 * Real.exp (4 * max F 1)) * Real.exp (4 * max F 1) = E / 8 := by field_simp
    linarith
  have halt' : 3 * E / 8 ≤ altP p (phiI N W s) := by linarith
  have hT := Tp_bounds hφ
  have hTε : Tp (phiI N W s) p < ε := lt_of_le_of_lt hT.2 (hP1 p (le_of_max_le_right hP))
  -- size of x
  have hx := x_lower hs hb hσ0 hσ1 hS hmf
  have hM : 0 < max 1 (Ac N W K K) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hxpos : 0 < xc N W K := lt_of_lt_of_le (div_pos hσ0 hM) hx
  set ρ := Dr W K / ((N : ℝ) - K + 1) with hρ
  have hρ0 : 0 ≤ ρ := by
    have := hs.D_ge
    have : (K : ℝ) ≤ N := by exact_mod_cast (show K ≤ N by have := hs.hn; have := hs.hkw; omega)
    rw [hρ]; apply div_nonneg <;> linarith
  have hρM : ρ * max 1 (Ac N W K K) ≤ Cρ := by
    rcases le_total 1 (Ac N W K K) with h | h
    · rw [max_eq_right h]; exact hρA
    · rw [max_eq_left h, mul_one]
      have := abs_nonneg ((1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2))
      simp only [Cρ]; linarith
  have hρx : ρ ≤ Cρ / σ * xc N W K := by
    have h1 : σ ≤ xc N W K * max 1 (Ac N W K K) := by rwa [div_le_iff₀ hM] at hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ0]
    nlinarith
  -- the correction
  have hy0 := hb.y_nonneg
  have hy1 : yc N W K ≤ 1 := by have := hb.xy_le; have := hb.x_nonneg; linarith
  have hL0 := Lc_nonneg hs
  have hDa : 0 ≤ Dr W K / ((W : ℝ) - s) ∧ Dr W K / ((W : ℝ) - s) ≤ 1 := by
    have hD := hs.D_ge
    have hsk' : (s : ℝ) + 1 ≤ K := by exact_mod_cast hsk
    have : Dr W K ≤ (W : ℝ) - s := by unfold Dr at hD ⊢; linarith
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 this⟩
  have hcorr : |(-1 : ℝ) ^ p * ρ * Tp (phiI N W s) p * (Dr W K / ((W : ℝ) - s) - yc N W K * Lc N W K)|
      ≤ ρ * ε * (1 + Lmax) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hρ0,
      abs_of_nonneg hT.1]
    have hyL0 : 0 ≤ yc N W K * Lc N W K := mul_nonneg hy0 hL0
    have hyL1 : yc N W K * Lc N W K ≤ Lmax := (mul_le_of_le_one_left hL0 hy1).trans hLm
    have h1 : |Dr W K / ((W : ℝ) - s) - yc N W K * Lc N W K| ≤ 1 + Lmax := by
      rw [abs_le]; constructor <;> linarith [hDa.1, hDa.2]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTε.le hρ0)
      (abs_nonneg (Dr W K / ((W : ℝ) - s) - yc N W K * Lc N W K))
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ0 hε.le)
    linarith
  have hfin : ρ * ε * (1 + Lmax) ≤ xc N W K * E / 4 := by
    have h1 : ρ * ε * (1 + Lmax) ≤ Cρ / σ * xc N W K * ε * (1 + Lmax) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρx hε.le) (by positivity)
    have h2 : Cρ / σ * xc N W K * ε * (1 + Lmax) = xc N W K * E / 4 := by
      simp only [ε]; field_simp
    linarith
  unfold PhiI
  rw [← hp]
  have := le_abs_self ((-1 : ℝ) ^ p * ρ * Tp (phiI N W s) p *
    (Dr W K / ((W : ℝ) - s) - yc N W K * Lc N W K))
  have hxa : xc N W K * (3 * E / 8) ≤ xc N W K * altP p (phiI N W s) :=
    mul_le_mul_of_nonneg_left halt' hxpos.le
  have hxE : 0 < xc N W K * E := mul_pos hxpos hE
  linarith

/-- Uniform positivity of `Φ_H` at large offsets. -/
theorem unifH (hξ : xi t c < 2) : ∃ Lb : ℕ, ∀ᶠ m in atTop, ∀ j, k m < j → j ≤ w m →
    Lb ≤ j - k m → 0 < PhiH (n m) (w m) (k m) j := by
  have hc := R.hc
  set F : ℝ := 1 / c + 1 with hFdef
  have hF0 : 0 ≤ F := by positivity
  set Lmax : ℝ := 1 / xi t c + 1
  have hxi := R.xi_pos
  have hLmax : 0 < Lmax := by positivity
  set E : ℝ := Real.exp (-F)
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨P0, hP0⟩ := altP_lower F hF0
  have hε : 0 < E / (16 * (1 + Lmax)) := by positivity
  obtain ⟨P1, hP1⟩ := (Filter.eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) F).eventually (gt_mem_nhds hε)))
  refine ⟨max P0 P1, ?_⟩
  have hε1 : 0 < E / (16 * Real.exp (4 * max F 1)) := by positivity
  have hε2 : 0 < E / (16 * Real.exp F) := by positivity
  filter_upwards [R.ev_unif hξ (show 1 / c < F by linarith) (show 1 / xi t c < Lmax by linarith)
    (show _ < |(1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2)| + 1 by linarith) hε1 hε2]
    with m hm j hkj hjw hP
  obtain ⟨hs, hb, -, -, hβ, hwb, hdl, hRk, hLm, -, -⟩ := hm
  set N := n m; set W := w m; set K := k m
  set l := j - K with hl
  have hW1 : 1 ≤ W := by have := hs.hkw; omega
  have hφ : ∀ q, q < l + 1 → 0 ≤ phiH N W j q ∧ phiH N W j q ≤ F := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, -⟩ := phiH_bounds hβ hW1 (j := j) (q := q) hjw (by omega)
    exact ⟨h1, h2.trans hwb⟩
  have hu := (phiH_bounds hβ hW1 (j := j) (q := 0) hjw (by omega)).1
  have hcl : ∀ q, q < l → |phiH N W j q - phiH N W j 0| ≤ dl N W * ((q : ℝ) + 1) :=
    fun q hq => (phiH_bounds hβ hW1 (j := j) (q := q) hjw (by omega)).2
  have hdl0 : 0 ≤ dl N W := by unfold dl; positivity
  have halt := hP0 l (le_of_max_le_left hP) (phiH N W j 0) (dl N W) (phiH N W j) hu.1
    (hu.2.trans hwb) hdl0 (fun q hq => hφ q (by omega)) hcl
  have hdlE : dl N W * Real.exp (4 * max F 1) ≤ E / 16 := by
    have h := mul_le_mul_of_nonneg_right hdl (Real.exp_pos (4 * max F 1)).le
    have e : E / (16 * Real.exp (4 * max F 1)) * Real.exp (4 * max F 1) = E / 16 := by field_simp
    linarith
  have hx0 := hb.x_nonneg
  have hy0 := hb.y_nonneg
  have hx1 : xc N W K ≤ 1 := by have := hb.xy_le; linarith
  have hy1 : yc N W K ≤ 1 := by have := hb.xy_le; linarith
  have hL0 := Lc_nonneg hs
  -- the x-part
  have hRb : ∀ i ∈ range l, 0 ≤ Rr N W K (j - i) ∧ Rr N W K (j - i) ≤ Rr N W K (K + 1) := by
    intro i hi; simp only [mem_range] at hi
    exact Rr_le_k1 hs (j - i) (by omega) (by omega)
  have hRk1 : Rr N W K (j - l) = 1 := by
    rw [show j - l = K by omega]; exact Rr_self (by have := hs.hkw; omega) (by have := hs.hn; omega)
  have hTl := Tp_bounds (φ := phiH N W j) (i := l) (fun q hq => hφ q (by omega))
  have hTl1 := Tp_bounds (φ := phiH N W j) (i := l + 1) hφ
  have hsumT := Tp_sum_le hF0 (φ := phiH N W j) (l := l) (fun q hq => hφ q (by omega))
  have hxsum : |∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Tp (phiH N W j) i * (xc N W K * Rr N W K (j - i))|
      ≤ Rr N W K (K + 1) * Real.exp F + Tp (phiH N W j) l := by
    rw [Finset.sum_range_succ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range l, |(-1 : ℝ) ^ i * Tp (phiH N W j) i * (xc N W K * Rr N W K (j - i))|
          ≤ ∑ i ∈ range l, Rr N W K (K + 1) * Tp (phiH N W j) i := by
            apply Finset.sum_le_sum; intro i hi
            obtain ⟨hR0, hR1⟩ := hRb i hi
            have hT0 := (Tp_bounds (φ := phiH N W j) (i := i)
              (fun q hq => hφ q (by simp at hi; omega))).1
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hT0,
              abs_of_nonneg (mul_nonneg hx0 hR0)]
            have hxR : xc N W K * Rr N W K (j - i) ≤ Rr N W K (K + 1) :=
              (mul_le_of_le_one_left hR0 hx1).trans hR1
            linarith [mul_le_mul_of_nonneg_left hxR hT0]
        _ = Rr N W K (K + 1) * ∑ i ∈ range l, Tp (phiH N W j) i := by rw [Finset.mul_sum]
        _ ≤ Rr N W K (K + 1) * Real.exp F := by
            apply mul_le_mul_of_nonneg_left hsumT
            exact (Rr_pos (by have := hs.hn; omega) (by have := hs.hkw; omega)
              (by have := hs.hkw; omega)).le
    · rw [hRk1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hTl.1, mul_one, abs_of_nonneg hx0]
      nlinarith [hTl.1]
  have hsplit : PhiH N W K j = altP l (phiH N W j) -
      ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Tp (phiH N W j) i * (xc N W K * Rr N W K (j - i)) +
      (-1 : ℝ) ^ (l + 1) * Tp (phiH N W j) (l + 1) * (yc N W K * Lc N W K) := by
    unfold PhiH
    rw [← hl, altP_eq_Tp, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  have hlast : |(-1 : ℝ) ^ (l + 1) * Tp (phiH N W j) (l + 1) * (yc N W K * Lc N W K)| ≤
      Tp (phiH N W j) (l + 1) * Lmax := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hTl1.1,
      abs_of_nonneg (mul_nonneg hy0 hL0)]
    apply mul_le_mul_of_nonneg_left _ hTl1.1
    nlinarith
  have hTlε : Tp (phiH N W j) l < E / (16 * (1 + Lmax)) :=
    lt_of_le_of_lt hTl.2 (hP1 l (le_of_max_le_right hP))
  have hTl1ε : Tp (phiH N W j) (l + 1) < E / (16 * (1 + Lmax)) :=
    lt_of_le_of_lt hTl1.2 (hP1 (l + 1) (by have := le_of_max_le_right hP; omega))
  have hRkE : Rr N W K (K + 1) * Real.exp F ≤ E / 16 := by
    have h := mul_le_mul_of_nonneg_right hRk (Real.exp_pos F).le
    have e : E / (16 * Real.exp F) * Real.exp F = E / 16 := by field_simp
    linarith
  have hA : Tp (phiH N W j) l ≤ E / 16 := by
    have : E / (16 * (1 + Lmax)) ≤ E / 16 := by
      apply div_le_div_of_nonneg_left hE.le (by norm_num); nlinarith
    linarith
  have hB : Tp (phiH N W j) (l + 1) * Lmax ≤ E / 16 := by
    have h1 : Tp (phiH N W j) (l + 1) * Lmax ≤ E / (16 * (1 + Lmax)) * Lmax :=
      mul_le_mul_of_nonneg_right hTl1ε.le hLmax.le
    have h2 : E / (16 * (1 + Lmax)) * Lmax ≤ E / 16 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  rw [hsplit]
  have h1 := neg_abs_le (∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Tp (phiH N W j) i *
    (xc N W K * Rr N W K (j - i)))
  have h2 := neg_abs_le ((-1 : ℝ) ^ (l + 1) * Tp (phiH N W j) (l + 1) * (yc N W K * Lc N W K))
  have h3 := le_abs_self (∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Tp (phiH N W j) i *
    (xc N W K * Rr N W K (j - i)))
  linarith

end Regime

end InfoTheory.PaperProofs.JohnsonLpTransition
