import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Main

/-!
# Section V: the algebra and limits behind the comparisons

The two combinatorial inputs of Section V are not formalized: the Cauchy–Schwarz bound
`M ≤ D N / (a² - N)` for `a`-sets on `N` points meeting pairwise in at most one point, and the
Ahlswede–Khachatrian complete intersection theorem (cited, used only for the comparison).
Everything computed from them in Section V is checked here:

* `plotkin_avg`, `plotkin_ratio`: the averaged shortened bound divided by `J` equals
  `D²(D+1)/((N-1)(a²-N)) = 1/A_k`, with `N = n-k+2`, `a = D+1`;
* `plotkin_lim`: `w / A_k → K` for `λ > 1`;
* `anticode_lim`: the index-one anticode ratio tends to `ξ`;
* `anticode_gap`, `anticode_gap_pos`, `sfun_lt_one`: `1/ξ - s(ξ) = (ξ-1)(2-ξ)/ξ² > 0` and
  `s(ξ) < 1` for `1 < ξ < 2`;
* `example_vals`: at `t = 1/2`, `c = 1/6`, `ξ = λ = 3/2`, `K = 9`, `K s(ξ) = 5`.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

private lemma ch_two_step (a j : ℕ) :
    ch a (j + 2) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) = ch a j * (((a : ℝ) - j) * ((a : ℝ) - j - 1)) := by
  have h1 := ch_succ' a j
  have h2 := ch_succ' a (j + 1)
  push_cast at h1 h2
  linear_combination ((j : ℝ) + 1) * h2 + ((a : ℝ) - j - 1) * h1

/-- Shortened Plotkin, finite form: the averaged bound `D N/(a²-N) · C(n,k-2)/C(w,k-2)` divided
by `J` equals `D²(D+1)/((N-1)(a²-N))`. -/
theorem plotkin_avg {n w k : ℕ} (hkw : k ≤ w) (hn : 2 * w ≤ n) (hk2 : 2 ≤ k)
    (ha : (n : ℝ) - k + 2 < (Dr w k + 1) ^ 2) :
    Dr w k * ((n : ℝ) - k + 2) / ((Dr w k + 1) ^ 2 - ((n : ℝ) - k + 2)) *
        (ch n (k - 2) / ch w (k - 2)) / Jb n w k =
      Dr w k ^ 2 * (Dr w k + 1) / (((n : ℝ) - k + 1) * ((Dr w k + 1) ^ 2 - ((n : ℝ) - k + 2))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hwn : w ≤ n := by omega
  have hcw := ch_pos (a := w) (b := j) (by omega)
  have hcn := ch_pos (a := n) (b := j) (by omega)
  have ew := ch_two_step w j
  have en := ch_two_step n j
  have hw' : ((j : ℝ) + 2) ≤ w := by exact_mod_cast hkw
  have hn' : (2 : ℝ) * w ≤ n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hgap : 0 < (Dr w (j + 2) + 1) ^ 2 - ((n : ℝ) - ((j + 2 : ℕ) : ℝ) + 2) := by linarith
  have hJ1 : ch w (j + 2) = ch w j * (((w : ℝ) - j) * ((w : ℝ) - j - 1)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; exact ew
  have hJ2 : ch n (j + 2) = ch n j * (((n : ℝ) - j) * ((n : ℝ) - j - 1)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; exact en
  unfold Jb
  rw [hJ1, hJ2]
  unfold Dr at hgap ⊢
  push_cast at hgap ⊢
  have h1 : (0 : ℝ) < (w : ℝ) - j - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - j - 1 := by linarith
  have h3 : (0 : ℝ) < (w : ℝ) - j := by linarith
  have h4 : (0 : ℝ) < (n : ℝ) - j := by linarith
  have e1 : (w : ℝ) - (j + 2) + 1 = (w : ℝ) - j - 1 := by ring
  have e2 : (n : ℝ) - (j + 2) + 2 = (n : ℝ) - j := by ring
  have e3 : (n : ℝ) - (j + 2) + 1 = (n : ℝ) - j - 1 := by ring
  rw [e1, e2, e3] at *
  have hg : (w : ℝ) - j - 1 + 1 = (w : ℝ) - j := by ring
  rw [hg] at *
  have hgne := hgap.ne'
  field_simp
  try ring

/-- Shortened Plotkin: `D²(D+1)/((N-1)(a²-N)) = 1/A_k`. -/
theorem plotkin_ratio {n w k : ℕ} (hkw : k ≤ w) (hn : 2 * w ≤ n) (hk2 : 2 ≤ k)
    (ha : (n : ℝ) - k + 2 < (Dr w k + 1) ^ 2) :
    Dr w k ^ 2 * (Dr w k + 1) / (((n : ℝ) - k + 1) * ((Dr w k + 1) ^ 2 - ((n : ℝ) - k + 2))) =
      1 / Ac n w k k := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkw' : (k : ℝ) ≤ w := by exact_mod_cast hkw
  have hn' : (2 : ℝ) * w ≤ n := by exact_mod_cast hn
  have hD : 0 < Dr w k := by unfold Dr; linarith
  have hgap : 0 < (Dr w k + 1) ^ 2 - ((n : ℝ) - k + 2) := by linarith
  have hN : (0 : ℝ) < (n : ℝ) - k + 1 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hD1 : Dr w k + 1 ≠ 0 := by linarith
  have hDn := hD.ne'
  have hgn := hgap.ne'
  have hNn := hN.ne'
  have hAk : Ac n w k k = ((n : ℝ) - k + 1) * ((Dr w k + 1) ^ 2 - ((n : ℝ) - k + 2)) /
      (Dr w k ^ 2 * (Dr w k + 1)) := by
    unfold Ac Xh Qr
    field_simp
    ring
  rw [hAk, one_div_div]

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

/-- `w / A_k → K` when `λ > 1` (shortened Plotkin is `~ K J / w`). -/
theorem plotkin_lim (hl : 1 < lam t c) :
    Tendsto (fun m => (w m : ℝ) / Ac (n m) (w m) (k m) (k m)) atTop (𝓝 (Kc t c)) := by
  have hκ : (1 - t) * (lam t c - 1) / lam t c ^ 2 ≠ 0 :=
    (div_pos (mul_pos (by linarith [R.ht1]) (by linarith))
      (by have := R.lam_pos; positivity)).ne'
  have h := R.Ak_lim.inv₀ hκ
  rw [show ((1 - t) * (lam t c - 1) / lam t c ^ 2)⁻¹ = Kc t c by unfold Kc; rw [inv_div]] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [Pi.inv_apply, inv_div]

/-- The index-one anticode ratio of Section V tends to `ξ`. -/
theorem anticode_lim :
    Tendsto (fun m => (((k m : ℝ) + 2) * ((w m : ℝ) - k m) * ((n m : ℝ) - w m) +
        ((w m : ℝ) - k m) * ((w m : ℝ) - k m - 1)) /
        (((n m : ℝ) - k m) * ((n m : ℝ) - k m - 1))) atTop (𝓝 (xi t c)) := by
  have hu := R.inv_w
  have hκ := R.hk
  have hν := R.hn
  have hc := R.hc
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hnum := (((hκ.add (hu.const_mul 2)).mul (h1.sub hκ)).mul
      (hν.sub hu)).add (((h1.sub hκ).mul ((h1.sub hκ).sub hu)).mul (hu.pow 2))
  have hden := (hν.sub (hκ.mul hu)).mul ((hν.sub (hκ.mul hu)).sub (hu.pow 2))
  have h := hnum.div hden (by
    rw [show (c - t * 0) * (c - t * 0 - 0 ^ 2) = c * c by ring]; positivity)
  have hlimv : ((t + 2 * 0) * (1 - t) * (c - 0) + (1 - t) * (1 - t - 0) * 0 ^ 2) /
      ((c - t * 0) * (c - t * 0 - 0 ^ 2)) = xi t c := by
    have e : ((t + 2 * 0) * (1 - t) * (c - 0) + (1 - t) * (1 - t - 0) * 0 ^ 2) /
        ((c - t * 0) * (c - t * 0 - 0 ^ 2)) = t * (1 - t) * c / (c * c) := by ring
    rw [e]
    unfold xi
    have := hc.ne'
    field_simp
    try ring
  rw [hlimv] at h
  refine h.congr' ?_
  filter_upwards [R.std, R.hw.eventually (eventually_gt_atTop 1)] with m hs hw1
  try simp only [Pi.div_apply]
  have hkw : (k m : ℝ) ≤ w m := by
    have := hs.hkw
    exact_mod_cast (by omega : k m ≤ w m)
  have hn2 : (2 : ℝ) * w m ≤ n m := by exact_mod_cast hs.hn
  have hwne : (w m : ℝ) ≠ 0 := by linarith
  have hk0 : (0 : ℝ) ≤ k m := Nat.cast_nonneg _
  have h1 : (n m : ℝ) - k m - 1 ≠ 0 := by linarith
  have h2 : (n m : ℝ) - k m ≠ 0 := by linarith
  have h3 : (n m : ℝ) / (w m : ℝ) ^ 2 - (k m : ℝ) / w m * (1 / (w m : ℝ)) ≠ 0 := by
    rw [show (n m : ℝ) / (w m : ℝ) ^ 2 - (k m : ℝ) / w m * (1 / (w m : ℝ)) =
      ((n m : ℝ) - k m) / (w m : ℝ) ^ 2 by field_simp]
    exact div_ne_zero h2 (pow_ne_zero 2 hwne)
  field_simp
  try ring

end Regime

/-- `1/ξ - s(ξ) = (ξ-1)(2-ξ)/ξ²` for `ξ > 1`. -/
theorem anticode_gap {u : ℝ} (h1 : 1 < u) : 1 / u - sfun u = (u - 1) * (2 - u) / u ^ 2 := by
  unfold sfun
  rw [max_eq_left (by linarith)]
  have : u ≠ 0 := by linarith
  field_simp
  ring

/-- The full LP strictly beats the anticode bound for `1 < ξ < 2`. -/
theorem anticode_gap_pos {u : ℝ} (h1 : 1 < u) (h2 : u < 2) : sfun u < 1 / u := by
  have := anticode_gap h1
  have : 0 < (u - 1) * (2 - u) / u ^ 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- The full LP improves the shortened Plotkin constant by the factor `s(ξ) < 1` for `ξ > 1`. -/
theorem sfun_lt_one {u : ℝ} (h1 : 1 < u) : sfun u < 1 := by
  unfold sfun
  rw [max_eq_left (by linarith)]
  have : 0 < 2 * (u - 1) / u ^ 2 := div_pos (by linarith) (by positivity)
  linarith

/-- The worked example `t = 1/2`, `c = 1/6`. -/
theorem example_vals :
    xi (1 / 2) (1 / 6) = 3 / 2 ∧ lam (1 / 2) (1 / 6) = 3 / 2 ∧ Kc (1 / 2) (1 / 6) = 9 ∧
      Kc (1 / 2) (1 / 6) * sfun (xi (1 / 2) (1 / 6)) = 5 := by
  have hx : xi (1 / 2) (1 / 6) = 3 / 2 := by unfold xi; norm_num
  have hl : lam (1 / 2) (1 / 6) = 3 / 2 := by unfold lam; norm_num
  have hK : Kc (1 / 2) (1 / 6) = 9 := by unfold Kc; rw [hl]; norm_num
  refine ⟨hx, hl, hK, ?_⟩
  rw [hK, hx]
  unfold sfun
  rw [max_eq_left (by norm_num)]
  norm_num

end InfoTheory.PaperProofs.JohnsonLpTransition
