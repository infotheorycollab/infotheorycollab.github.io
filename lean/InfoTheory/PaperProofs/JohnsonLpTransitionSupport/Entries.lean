import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Finite
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.AltSum

/-!
# Exact forms of the omitted entries (Section IV, (entry) and the Hahn-side formula)
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- `R_r = C(w,r) C(n,k) / (C(n,r) C(w,k))`. -/
noncomputable def Rr (n w k r : ℕ) : ℝ := ch w r * ch n k / (ch n r * ch w k)
/-- `L = (Q+2)/(D k)`. -/
noncomputable def Lc (n w k : ℕ) : ℝ := (Qr n k + 2) / (Dr w k * k)
/-- Intersection-side factors `(a-q)^2/(N-q)`, `a = w-s`, `N = n-s`. -/
noncomputable def phiI (n w s q : ℕ) : ℝ := ((w : ℝ) - s - q) ^ 2 / ((n : ℝ) - s - q)
/-- Hahn-side factors `(j-q)(w-j+q+1)/(n+2-2j+q)`. -/
noncomputable def phiH (n w j q : ℕ) : ℝ :=
  ((j : ℝ) - q) * ((w : ℝ) - j + q + 1) / ((n : ℝ) + 2 - 2 * j + q)
/-- Normalized products `T_i = (Π_{q<i} φ_q)/i!`. -/
noncomputable def Tp (φ : ℕ → ℝ) (i : ℕ) : ℝ := (∏ q ∈ range i, φ q) / (i.factorial : ℝ)

lemma altP_eq_Tp (p : ℕ) (φ : ℕ → ℝ) : altP p φ = ∑ i ∈ range (p + 1), (-1 : ℝ) ^ i * Tp φ i := by
  unfold altP Tp; apply Finset.sum_congr rfl; intro i _; ring

lemma ch_succ' (a i : ℕ) : ch a (i + 1) * ((i : ℝ) + 1) = ch a i * ((a : ℝ) - i) := by
  rcases le_or_gt i a with h | h
  · have := Nat.choose_succ_right_eq a i
    unfold ch
    have h' : ((a - i : ℕ) : ℝ) = (a : ℝ) - i := by rw [Nat.cast_sub h]
    rw [← h']; exact_mod_cast this
  · rw [ch_eq_zero h, ch_eq_zero (by omega)]; ring

lemma alt_ch_partial (a : ℕ) (ha : 0 < a) : ∀ p : ℕ,
    ∑ i ∈ range (p + 1), (-1 : ℝ) ^ i * ch a i = (-1 : ℝ) ^ p * ch a p * (((a : ℝ) - p) / a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  intro p
  induction p with
  | zero =>
    rw [Finset.sum_range_one]; unfold ch; simp [ha'.ne']
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have hc := ch_succ' a p
    have e1 : ch a (p + 1) = ch a p * ((a : ℝ) - p) / ((p : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; exact hc
    rw [e1]; push_cast
    field_simp
    ring

section
variable {n w k : ℕ}

lemma Rr_succ (hn : w ≤ n) {r : ℕ} (hr : r < w) :
    Rr n w k (r + 1) * ((n : ℝ) - r) = Rr n w k r * ((w : ℝ) - r) := by
  unfold Rr
  have h1 := ch_succ' w r
  have h2 := ch_succ' n r
  have hpos : 0 < ch n r := ch_pos (by omega)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have e1 : ch w (r + 1) = ch w r * ((w : ℝ) - r) / ((r : ℝ) + 1) := by
    rw [eq_div_iff hr1.ne']; exact h1
  have e2 : ch n (r + 1) = ch n r * ((n : ℝ) - r) / ((r : ℝ) + 1) := by
    rw [eq_div_iff hr1.ne']; exact h2
  have hnr : (0 : ℝ) < (n : ℝ) - r := by
    have : (r : ℝ) < n := by exact_mod_cast (show r < n by omega)
    linarith
  rcases eq_or_ne (ch w k) 0 with hk | hk
  · simp [hk]
  rw [e1, e2]
  field_simp

lemma Rr_self (hkw : k ≤ w) (hwn : w ≤ n) : Rr n w k k = 1 := by
  unfold Rr
  have := ch_pos (a := n) (b := k) (by omega)
  have := ch_pos (a := w) (b := k) hkw
  field_simp

lemma Rr_pos (hn : w ≤ n) (hkw : k ≤ w) {r : ℕ} (hr : r ≤ w) : 0 < Rr n w k r := by
  unfold Rr
  have := ch_pos (a := n) (b := k) (by omega)
  have := ch_pos (a := w) (b := k) hkw
  have := ch_pos (a := w) (b := r) hr
  have := ch_pos (a := n) (b := r) (by omega)
  positivity

lemma Rr_km1 (hs : Std n w k) : Rr n w k (k - 1) = ((n : ℝ) - k + 1) / Dr w k := by
  have hk := hs.hk
  have h := Rr_succ (n := n) (w := w) (k := k) (by have := hs.hn; omega) (r := k - 1)
    (by have := hs.hkw; omega)
  rw [show k - 1 + 1 = k by omega, Rr_self (by have := hs.hkw; omega) (by have := hs.hn; omega)] at h
  have hD := hs.D_ge
  have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc] at h
  unfold Dr
  rw [eq_div_iff (by unfold Dr at hD; linarith)]
  linear_combination -h

/-- `C(w-s,i) R_{s+i} = R_s T_i` for the intersection factors. -/
lemma ch_R_prod (hn : 2 * w ≤ n) {s : ℕ} (hs : s ≤ w) :
    ∀ i, s + i ≤ w → ch (w - s) i * Rr n w k (s + i) = Rr n w k s * Tp (phiI n w s) i := by
  intro i
  induction i with
  | zero => intro _; simp [Tp, ch]
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    have hR := Rr_succ (n := n) (w := w) (k := k) (by omega) (r := s + i) (by omega)
    have hc := ch_succ' (w - s) i
    have hN : (0 : ℝ) < (n : ℝ) - s - i := by
      have : ((s + i : ℕ) : ℝ) < n := by exact_mod_cast (show s + i < n by omega)
      push_cast at this; linarith
    have hcast : ((w - s : ℕ) : ℝ) = (w : ℝ) - s := by rw [Nat.cast_sub hs]
    rw [hcast] at hc
    have e1 : ch (w - s) (i + 1) = ch (w - s) i * ((w : ℝ) - s - i) / ((i : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; linear_combination hc
    have e2 : Rr n w k (s + (i + 1)) = Rr n w k (s + i) * ((w : ℝ) - s - i) / ((n : ℝ) - s - i) := by
      rw [eq_div_iff hN.ne', show s + (i + 1) = s + i + 1 by ring]
      push_cast at hR; linear_combination hR
    rw [e1, e2]
    have e3 : ch (w - s) i * ((w : ℝ) - s - i) / ((i : ℝ) + 1) *
        (Rr n w k (s + i) * ((w : ℝ) - s - i) / ((n : ℝ) - s - i)) =
        (ch (w - s) i * Rr n w k (s + i)) * (((w : ℝ) - s - i) ^ 2 / ((n : ℝ) - s - i)) /
          ((i : ℝ) + 1) := by ring
    rw [e3, IH]
    unfold Tp phiI
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hf : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    field_simp

/-- Moments of the candidate below degree `k`. -/
lemma Mt_pstar_low (hs : Std n w k) {r : ℕ} (hr : r < k) :
    Mt n w k (pstar n w k) r = ch w r * (xc n w k * Rr n w k r) +
      (if r = k - 1 then yc n w k * ch w (k - 1) * Lc n w k else 0) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  have hk := hs.hk
  rw [Mt_eq_sum_beta hs.hn hkw]
  set A := ee n w r 0 * (ch w k * xc n w k / ee n w k 0) with hA
  set B := ee n w r (k - 1) * (ch w k * yc n w k / ee n w k (k - 1)) with hB
  have hterm : ∀ i ∈ range (k + 1), ee n w r i * (ch w k * pstar n w k (k - i) / ee n w k i) =
      (if i = 0 then A else 0) + (if i = k - 1 then B else 0) := by
    intro i hi
    simp only [mem_range] at hi
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos rfl, if_neg (by omega), add_zero, hA]
      unfold pstar; rw [Nat.sub_zero, if_pos rfl]
    by_cases h1 : i = k - 1
    · subst h1
      rw [if_neg h0, if_pos rfl, zero_add, hB]
      unfold pstar
      rw [show k - (k - 1) = 1 by omega, if_neg (by omega), if_pos rfl]
    rw [if_neg h0, if_neg h1, add_zero]
    by_cases hik : i = k
    · subst hik; rw [ee_of_lt hr]; ring
    unfold pstar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (k + 1)) 0,
    Finset.sum_ite_eq' (range (k + 1)) (k - 1), if_pos (by simp), if_pos (by simp only [mem_range]; omega)]
  have hA' : A = ch w r * (xc n w k * Rr n w k r) := by
    rw [hA, ee_k0 (by omega) (by have := hs.hn; omega), ee_k0 hkw (by have := hs.hn; omega)]
    unfold Rr
    have := ch_pos (a := n) (b := k) (by have := hs.hn; omega)
    have := ch_pos (a := w) (b := k) hkw
    have := ch_pos (a := n) (b := r) (by have := hs.hn; omega)
    have := ch_pos (a := w) (b := r) (by omega)
    field_simp
  rw [hA']
  congr 1
  split_ifs with hrk
  · subst hrk
    rw [hB]
    have he := ee_km1 hs (h := 1) (by omega)
    have hpos := ee_pos (n := n) (w := w) (r := k) (i := k - 1) hs.hn (by omega) hkw
    rw [he, Xh_one, ch_k hs]
    unfold Lc
    have hD := hs.D_ge
    have hkr : (2 : ℝ) ≤ k := hs.k_ge
    field_simp
  · rw [hB, ee_of_lt (by omega)]; ring

/-- The intersection entries of the candidate, (entry). -/
theorem entryI (hs : Std n w k) {s : ℕ} (hsk : s < k) :
    aP n w k (pstar n w k) s = ch w s * Rr n w k s *
      (xc n w k * altP (k - 1 - s) (phiI n w s) -
        (-1 : ℝ) ^ (k - 1 - s) * (Dr w k / ((n : ℝ) - k + 1)) * Tp (phiI n w s) (k - 1 - s) *
          (Dr w k / ((w : ℝ) - s) - yc n w k * Lc n w k)) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  have hk := hs.hk
  have hD := hs.D_ge
  set p := k - 1 - s with hp
  rw [aP_low hs.hn hkw (pstar_sum hs) hsk]
  have hsplit : k = s + (p + 1) := by omega
  set f : ℕ → ℝ := fun r => (-1 : ℝ) ^ (r - s) * ch r s * (Mt n w k (pstar n w k) r - ch w r)
    with hf
  have hsum : ∑ r ∈ range k, f r = ∑ i ∈ range (p + 1), f (s + i) := by
    rw [hsplit, Finset.sum_range_add]
    have : ∑ r ∈ range s, f r = 0 := by
      apply Finset.sum_eq_zero; intro r hr; simp only [mem_range] at hr
      rw [hf]; simp only; rw [ch_eq_zero hr]; ring
    rw [this, zero_add]
  rw [hsum]
  set Y := yc n w k * ch w (k - 1) * Lc n w k
  have hterm : ∀ i ∈ range (p + 1), f (s + i) =
      ch w s * (xc n w k * ((-1 : ℝ) ^ i * (ch (w - s) i * Rr n w k (s + i))) -
        (-1 : ℝ) ^ i * ch (w - s) i) +
      (if i = p then (-1 : ℝ) ^ p * ch (k - 1) s * Y else 0) := by
    intro i hi
    simp only [mem_range] at hi
    rw [hf]; simp only
    rw [Mt_pstar_low hs (by omega), show s + i - s = i by omega]
    have hcm : ch w (s + i) * ch (s + i) s = ch w s * ch (w - s) i := by
      have := Nat.choose_mul (n := w) (k := s + i) (s := s) (by omega)
      rw [show s + i - s = i by omega] at this
      unfold ch; exact_mod_cast this
    by_cases hip : i = p
    · rw [if_pos (show s + i = k - 1 by omega), if_pos hip]
      subst hip
      rw [show s + p = k - 1 by omega] at hcm ⊢
      linear_combination (-1 : ℝ) ^ p * (xc n w k * Rr n w k (k - 1) - 1) * hcm
    · rw [if_neg (show s + i ≠ k - 1 by omega), if_neg hip]
      linear_combination (-1 : ℝ) ^ i * (xc n w k * Rr n w k (s + i) - 1) * hcm
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (p + 1)) p,
    if_pos (by simp), ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprod : ∀ i ∈ range (p + 1), (-1 : ℝ) ^ i * (ch (w - s) i * Rr n w k (s + i)) =
      Rr n w k s * ((-1 : ℝ) ^ i * Tp (phiI n w s) i) := by
    intro i hi; simp only [mem_range] at hi
    rw [ch_R_prod hs.hn (by omega) i (by omega)]; ring
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, ← altP_eq_Tp]
  have hws : 0 < w - s := by omega
  rw [alt_ch_partial (w - s) hws p]
  -- C(w-s,p) = R_s T_p D/(n-k+1)
  have hCp := ch_R_prod (n := n) (k := k) hs.hn (s := s) (by omega) p (by omega)
  rw [show s + p = k - 1 by omega, Rr_km1 hs] at hCp
  have hnk : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by have := hs.hn; omega)
    linarith
  have hDpos : (0 : ℝ) < Dr w k := by linarith
  have hC : ch (w - s) p = Rr n w k s * Tp (phiI n w s) p * (Dr w k / ((n : ℝ) - k + 1)) := by
    rw [← hCp]; field_simp
  have hck : ch (k - 1) s * ch w (k - 1) = ch w s * ch (w - s) p := by
    have := Nat.choose_mul (n := w) (k := k - 1) (s := s) (by omega)
    rw [show k - 1 - s = p by omega] at this
    unfold ch; rw [mul_comm]; exact_mod_cast this
  have hcast1 : ((w - s : ℕ) : ℝ) = (w : ℝ) - s := by rw [Nat.cast_sub (by omega)]
  have hcast2 : (((w - s : ℕ) : ℝ) - p) = Dr w k := by
    rw [hcast1, hp]; unfold Dr
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast2, hcast1]
  have hY : (-1 : ℝ) ^ p * ch (k - 1) s * Y =
      (-1 : ℝ) ^ p * ch w s * ch (w - s) p * (yc n w k * Lc n w k) := by
    unfold Y; linear_combination (-1 : ℝ) ^ p * yc n w k * Lc n w k * hck
  rw [hY, hC]
  ring

/-- `C(w,r) R_r` is a multiple of `e_{r0}`. -/
lemma chR_eq_ee (hn : 2 * w ≤ n) (hkw : k ≤ w) {r : ℕ} (hr : r ≤ w) :
    ch w r * Rr n w k r = ee n w r 0 * (ch n k / ch w k) := by
  rw [ee_k0 hr (by omega)]
  unfold Rr
  have := ch_pos (a := n) (b := r) (by omega)
  have := ch_pos (a := w) (b := k) hkw
  field_simp

/-- `cc(j, j-i) C(w, j-i) = (-1)^i T_i cc(j,j) C(w,j)`. -/
lemma ccH_prod (hn : 2 * w ≤ n) {j : ℕ} (hjw : j ≤ w) :
    ∀ i, i ≤ j → cc n w j (j - i) * ch w (j - i) =
      (-1 : ℝ) ^ i * Tp (phiH n w j) i * (cc n w j j * ch w j) := by
  intro i
  induction i with
  | zero => intro _; simp [Tp]
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    set r := j - (i + 1) with hr
    have hr1 : r + 1 = j - i := by omega
    have hcs := cc_succ (n := n) (w := w) (j := j) (r := r) hn (by omega) hjw
    have hch := ch_succ' w r
    rw [hr1] at hcs hch
    have c1 : ((j - r : ℕ) : ℝ) = (i : ℝ) + 1 := by
      rw [show j - r = i + 1 by omega]; push_cast; ring
    have c2 : ((n + 1 - j - r : ℕ) : ℝ) = (n : ℝ) + 2 - 2 * j + i := by
      have : n + 1 - j - r + 2 * j = n + 2 + i := by omega
      have h' : ((n + 1 - j - r : ℕ) : ℝ) + 2 * j = n + 2 + i := by exact_mod_cast this
      linarith
    have c3 : ((w - r : ℕ) : ℝ) = (w : ℝ) - j + i + 1 := by
      have : w - r + j = w + i + 1 := by omega
      have h' : ((w - r : ℕ) : ℝ) + j = w + i + 1 := by exact_mod_cast this
      linarith
    have c4 : (r : ℝ) = (j : ℝ) - i - 1 := by
      have : r + i + 1 = j := by omega
      have h' : (r : ℝ) + i + 1 = j := by exact_mod_cast this
      linarith
    rw [c1, c2, c3] at hcs
    rw [c4] at hch
    have hden : (0 : ℝ) < (n : ℝ) + 2 - 2 * j + i := by
      have : (2 * j : ℝ) ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
      have : (0 : ℝ) ≤ i := by positivity
      linarith
    have hwr : (0 : ℝ) < (w : ℝ) - j + i + 1 := by
      have : (j : ℝ) ≤ w := by exact_mod_cast hjw
      have : (0 : ℝ) ≤ i := by positivity
      linarith
    -- cc(j,r) = -cc(j,r+1) (w-r)^2 / ((i+1)(n+2-2j+i)),  ch w r = ch w (r+1) (j-i)/(w-r)
    have e1 : cc n w j r = -(cc n w j (j - i) * ((w : ℝ) - j + i + 1) ^ 2) /
        (((i : ℝ) + 1) * ((n : ℝ) + 2 - 2 * j + i)) := by
      rw [eq_div_iff (by positivity)]; exact hcs
    have e2 : ch w r = ch w (j - i) * ((j : ℝ) - i - 1 + 1) / ((w : ℝ) - j + i + 1) := by
      rw [eq_div_iff hwr.ne']
      linear_combination -hch + 0 * c4
    rw [e1, e2]
    have e3 : -(cc n w j (j - i) * ((w : ℝ) - j + i + 1) ^ 2) /
        (((i : ℝ) + 1) * ((n : ℝ) + 2 - 2 * j + i)) *
        (ch w (j - i) * ((j : ℝ) - i - 1 + 1) / ((w : ℝ) - j + i + 1)) =
        -(cc n w j (j - i) * ch w (j - i)) *
          (((j : ℝ) - i) * ((w : ℝ) - j + i + 1) / ((n : ℝ) + 2 - 2 * j + i)) / ((i : ℝ) + 1) := by
      field_simp
      ring
    rw [e3, IH]
    unfold Tp phiH
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hf : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    field_simp
    ring

/-- Residual moments after subtracting `x` times the trivial design. -/
noncomputable def Res (n w k : ℕ) (r : ℕ) : ℝ :=
  if r < k - 1 then 0 else if r = k - 1 then yc n w k * ch w (k - 1) * Lc n w k
  else ch w r * (1 - xc n w k * Rr n w k r)

lemma Mp_pstar_split (hs : Std n w k) {r : ℕ} (hr : r ≤ w) :
    Mp n w k (pstar n w k) r = xc n w k * (ch w r * Rr n w k r) + Res n w k r := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  have hk := hs.hk
  unfold Res
  rcases Nat.lt_or_ge r k with hrk | hrk
  · unfold Mp; rw [if_pos hrk.le, Mt_pstar_low hs hrk]
    by_cases h1 : r < k - 1
    · rw [if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_pos (by omega), if_pos (by omega)]; ring
  · rw [Mp_high hs.hn hkw (pstar_sum hs) hrk, if_neg (by omega), if_neg (by omega)]; ring

/-- The Hahn transforms of the candidate above degree `k`. -/
theorem entryH (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k) {j : ℕ}
    (hkj : k < j) (hjw : j ≤ w) :
    Bt n w (aP n w k (pstar n w k)) j = cc n w j j * ch w j *
      (∑ i ∈ range (j - k + 1), (-1 : ℝ) ^ i * Tp (phiH n w j) i *
          (1 - xc n w k * Rr n w k (j - i)) +
        (-1 : ℝ) ^ (j - k + 1) * Tp (phiH n w j) (j - k + 1) * (yc n w k * Lc n w k)) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  have hk := hs.hk
  rw [Bt_eq_sum_cc hH hs.hn _ hjw]
  have h1 : ∀ r ∈ range (j + 1), cc n w j r * mom w (aP n w k (pstar n w k)) r =
      xc n w k * (ch n k / ch w k) * (cc n w j r * ee n w r 0) + cc n w j r * Res n w k r := by
    intro r hr; simp only [mem_range] at hr
    rw [mom_aP _ (by omega), Mp_pstar_split hs (by omega), chR_eq_ee hs.hn hkw (by omega)]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ r ∈ range (j + 1), cc n w j r * ee n w r 0 = 0 := by
    rw [sum_range_extend _ (show j + 1 ≤ w + 1 by omega)
      (fun r hr _ => by rw [cc_of_lt (by omega)]; ring)]
    rw [cc_ee_inv hI hH hs.hn hjw (Nat.zero_le _), if_neg (by omega)]
  rw [h0, mul_zero, zero_add]
  -- reflect r = j - i
  rw [← sum_reflect (fun r => cc n w j r * Res n w k r) j]
  set l := j - k with hl
  have hcut : ∑ i ∈ range (j + 1), cc n w j (j - i) * Res n w k (j - i) =
      ∑ i ∈ range (l + 2), cc n w j (j - i) * Res n w k (j - i) := by
    symm
    apply sum_range_extend _ (by omega)
    intro i hi hi'
    unfold Res; rw [if_pos (by omega)]; ring
  rw [hcut, Finset.sum_range_succ]
  have hlast : cc n w j (j - (l + 1)) * Res n w k (j - (l + 1)) =
      (-1 : ℝ) ^ (l + 1) * Tp (phiH n w j) (l + 1) * (cc n w j j * ch w j) * (yc n w k * Lc n w k) := by
    rw [show j - (l + 1) = k - 1 by omega]
    unfold Res
    rw [if_neg (by omega), if_pos rfl]
    have := ccH_prod (n := n) (w := w) hs.hn hjw (l + 1) (by omega)
    rw [show j - (l + 1) = k - 1 by omega] at this
    linear_combination (yc n w k * Lc n w k) * this
  rw [hlast]
  have hmid : ∀ i ∈ range (l + 1), cc n w j (j - i) * Res n w k (j - i) =
      cc n w j j * ch w j * ((-1 : ℝ) ^ i * Tp (phiH n w j) i * (1 - xc n w k * Rr n w k (j - i))) := by
    intro i hi; simp only [mem_range] at hi
    unfold Res
    rw [if_neg (by omega), if_neg (by omega)]
    have := ccH_prod (n := n) (w := w) hs.hn hjw i (by omega)
    linear_combination (1 - xc n w k * Rr n w k (j - i)) * this
  rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum]
  ring

end

end InfoTheory.PaperProofs.JohnsonLpTransition
